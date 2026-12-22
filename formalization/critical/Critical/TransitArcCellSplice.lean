import Critical.TransitArcCellPair
import Critical.ResidualFast
import Critical.ResidualTape

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance firstCellSpliceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance firstCellSpliceTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


structure PatchPotential (V : Z₀ → Op) (w B : ℝ) : Prop where
  meas : ∀ f : H, Measurable (fun z => V z f)
  nn : 0 ≤ B
  bound : ∀ z, w^2*‖V z‖ ≤ B
  support : ∀ z {x : UnitTorus} {r : ℝ} {u : H}, Inside u x r → Inside (V z u) x r
  agree : ∀ z {x : UnitTorus} {R : ℝ} {u : H}, 0 < R → Inside u x (3*R) →
    V z u = V (splice x (12*R) R z) u

structure PatchLink (S : Z₀ → Op) (w C κ : ℝ) : Prop where
  meas : ∀ f : H, Measurable (fun z => S z f)
  nn : 0 ≤ C
  rapid : ∀ z, Rapid (S z) w C κ
  agree : ∀ z {x y : UnitTorus} {R : ℝ} {u : H}, 8*w ≤ R → dist x y ≤ R → Inside u y w →
    ‖S z u - S (splice x (12*R) R z) u‖ ≤ toll w C κ R * ‖u‖

theorem PatchPotential.image (hv : PatchPotential V w B) (hf : Probe w x f) (z : Z₀) :
    ‖V z f‖ ≤ 16*B := by
  refine ((V z).le_opNorm _).trans ((mul_le_mul_of_nonneg_left hf.size
    (norm_nonneg _)).trans ?_)
  linarith only [hv.bound z]

theorem PatchLink.measured (hs : PatchLink S w C κ)
    (hv : PatchPotential V w B) (hu : PatchPotential W w B) (f g : H) :
    Measurable (localEntry (cellForm V S W) f g) := by
  unfold localEntry cellForm
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.adjoint_inner_right]
  have hi : Continuous (fun p : H × H => ⟪p.1,p.2⟫_ℂ) := continuous_fst.inner continuous_snd
  exact hi.measurable.comp ((hv.meas f).prodMk
    (measurable_operator_apply_random S hs.meas (hu.meas g)))

theorem PatchLink.far (hs : PatchLink S w C κ)
    (hv : PatchPotential V w B) (hu : PatchPotential W w B) (hw : 0 < w)
    (hf : Probe w x f) (hg : Probe w y g) (hr : 8*w ≤ R) (hx : R ≤ dist x y) (z : Z₀) :
    ‖localEntry (cellForm V S W) f g z‖ ≤ toll w (256*B^2*C) κ R := by
  let v := S z (W z g)
  have he := (hv.support z hf.inside).disjoint (cut_inside y R v) (by linarith only [hr,hx,hw])
  have ht := hs.rapid z ((hu.support z hg.inside).mono
    (show w ≤ 2*w by linarith only [hw])) R
  have hi : localEntry (cellForm V S W) f g z = ⟪V z f,v-cut y R v⟫_ℂ := by
    rw [inner_sub_right,he,sub_zero,localEntry,cellForm,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.mul_apply]
  rw [hi]
  have hb := hv.nn
  have hc := hs.nn
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul (hv.image hf z)
    (ht.trans (mul_le_mul_of_nonneg_left (hu.image hg z) (by positivity)))
    (norm_nonneg _) (by positivity)).trans_eq (by unfold toll;ring))

end Residual
end Critical.Trajectory.FirstContact.Outer
