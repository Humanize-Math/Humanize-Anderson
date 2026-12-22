import Critical.TransitArcCellTransport
import Critical.TransitArcCellResolvent

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance firstCellVariationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance firstCellVariationTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open LinearFlow.Meter


theorem measurable_change (hv : ∀ f : H, Measurable (fun z => V z f))
    (hu : ∀ f : H, Measurable (fun z => W z f)) (r : ℝ) (f : H) :
    Measurable (fun z => cellDiff r V W z f) := by
  simp only [cellDiff,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply]
  exact measurable_const.smul ((hv _).sub (hu _))

theorem PatchPotential.change (hv : PatchPotential V w B) (hu : PatchPotential W w B)
    (hb : ∀ z, w^2*(|r| * ‖V z-W z‖) ≤ B) :
    PatchPotential (cellDiff r V W) w B := by
  refine ⟨measurable_change hv.meas hu.meas r,hv.nn,?_,?_,?_⟩
  · intro z
    rw [cellDiff,norm_smul (r:ℂ) (V z-W z),Complex.norm_real,Real.norm_eq_abs]
    exact hb z
  · intro z x r' u hi
    let a := (r:ℂ)
    simp only [cellDiff,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply]
    filter_upwards [hv.support z hi,hu.support z hi,Lp.coeFn_smul a (V z u-W z u),
      Lp.coeFn_sub (V z u) (W z u)] with y h₁ h₂ h₃ h₄ hy
    rw [h₃,Pi.smul_apply,h₄,Pi.sub_apply,h₁ hy,h₂ hy,sub_self,smul_zero]
  intro z x R u hr hi
  simp only [cellDiff,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    hv.agree z hr hi,hu.agree z hr hi]

theorem PatchPotential.vanish (hb : 0 ≤ B) (w : ℝ) :
    PatchPotential (fun _ => (0:Op)) w B := by
  refine ⟨fun _ => measurable_const,hb,fun _ => by simpa using hb,?_,fun _ {_ _ _} _ _ => rfl⟩
  intro z x r u _
  change Inside (0:H) x r
  filter_upwards [Lp.coeFn_zero ℂ 2 ν] with y hy _
  exact hy

theorem Rapid.half (hf : Rapid S₀ w C κ) (hw : 0 < w) (hk : 0 < κ)
    (hb : ‖S₀‖ ≤ w^2*J) (hc : 0 ≤ C) (hJ : 0 ≤ J) :
    Rapid S₀ w (J+C) (κ/2) := by
  intro x f hu R
  rcases le_total R 0 with h|h
  · have he : 1 ≤ Real.exp (-(κ/2*(R/w))) :=
      Real.one_le_exp_iff.mpr (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
        (by positivity) (div_nonpos_of_nonpos_of_nonneg h hw.le)))
    refine (tailPart_norm _ _ _).trans ((S₀.le_of_opNorm_le hb _).trans ?_)
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right hc) (sq_nonneg _)).trans
      (le_mul_of_one_le_right (by positivity) he)) (norm_nonneg _)
  refine (hf hu R).trans ?_
  have h₁ : C ≤ J+C := le_add_of_nonneg_left hJ
  have h₂ : κ/2 ≤ κ := half_le_self hk.le
  gcongr

end Residual
end Critical.Trajectory.FirstContact.Outer
