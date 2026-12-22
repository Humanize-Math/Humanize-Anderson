import Critical.ResidualSplit

/-! A two-sided expression for the lower polynomial. If two
potentials agree on both probes, the only possible change is in
the middle factor of the cubic term. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsFormFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsFormTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


def bilinear (K Y Z : Op) (f g : H) :=
  ⟪f,Y g⟫_ℂ - ⟪f,Z g⟫_ℂ + ⟪Y f,K (Y g)⟫_ℂ -
    (⟪K (Y f),Z g⟫_ℂ + ⟪Z f,K (Y g)⟫_ℂ) + ⟪K (Y f),Y (K (Y g))⟫_ℂ

theorem hermitian (γ : ℝ) (z : Ω) (a b : H) :
    ⟪a,freeNoise φ W i γ z b⟫_ℂ = ⟪freeNoise φ W i γ z a,b⟫_ℂ := by
  unfold freeNoise
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,torusMultiplication_symmetric _
      (fun x => Complex.conj_eq_iff_im.mpr (φ.sample_real W i.ε z x))]

theorem scaled_symm (t γ : ℝ) (z : Ω) (a b : H) :
    ⟪a,source φ W i t γ z b⟫_ℂ = ⟪source φ W i t γ z a,b⟫_ℂ := by
  rw [source,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,hermitian]

theorem bilinear_eq (γ c : ℝ) (f g : H) (z : Ω) :
    bornPair φ W i y γ c f g z =
    bilinear (y.a.shortGreen y.s) (freeNoise φ W i γ z) (massDrift c) f g := by
  let K := y.a.shortGreen y.s
  let Y := freeNoise φ W i γ z
  let Z := massDrift c
  have hh (u : H) : ⟪f,Y (K u)⟫_ℂ = ⟪K (Y f),u⟫_ℂ := by
    rw [hermitian,← y.a.sym_short]
  have hz (u : H) : ⟪f,Z u⟫_ℂ = ⟪Z f,u⟫_ℂ := by
    rw [show Z = ((c-1:ℝ):ℂ) • (1:Op) from rfl,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.one_apply,
      inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  change ⟪f,polynomial K Y Z g⟫_ℂ = bilinear K Y Z f g
  simp only [polynomial,bilinear,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.mul_apply,inner_add_right,inner_sub_right]
  rw [hh (Y g),hh (Z g),hh (Y (K (Y g))),hz (K (Y g)),y.a.sym_short]

theorem form_scaled (K Y Z : Op) (t : ℝ) (f g : H) :
    (t:ℂ)*bilinear K Y Z f g =
      ⟪f,((t:ℂ) • Y : Op) g⟫_ℂ - ⟪f,((t:ℂ) • Z : Op) g⟫_ℂ +
      ⟪((t:ℂ) • Y : Op) f,K (Y g)⟫_ℂ - (⟪K (Y f),((t:ℂ) • Z : Op) g⟫_ℂ +
      ⟪((t:ℂ) • Z : Op) f,K (Y g)⟫_ℂ) + ⟪K (Y f),((t:ℂ) • Y : Op) (K (Y g))⟫_ℂ := by
  simp only [bilinear,ContinuousLinearMap.smul_apply,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,mul_add,mul_sub]

theorem form_difference {K Y Y' Z : Op} (hf : Y f = Y' f) (hg : Y g = Y' g) :
    bilinear K Y Z f g - bilinear K Y' Z f g =
      ⟪K (Y f),(Y-Y') (K (Y g))⟫_ℂ := by
  simp only [bilinear,← hf,← hg,ContinuousLinearMap.sub_apply,inner_sub_right]
  ring

theorem born_meas (γ c : ℝ) (f g : H) : Measurable (bornPair φ W i y γ c f g) := by
  have hm : Measurable (exactPair y f g) := (innerSL ℂ f).measurable.comp (y.field_meas g)
  have he (z) : bornPair φ W i y γ c f g z =
      exactPair y f g z - value φ W i y γ c f g z := by rw [split,sub_sub_cancel]
  rw [funext he]
  exact hm.sub (value_meas φ W i y γ c f g)

end Residual

end Critical.Trajectory.FirstContact.Outer
