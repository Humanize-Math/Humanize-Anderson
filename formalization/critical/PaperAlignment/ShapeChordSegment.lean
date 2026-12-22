import PaperAlignment.ShapeChordSample
import PaperAlignment.ShapeChordSource

/-! Convexity yields uniform source bounds without imposing a common
exceptional set for an uncountable collection of parameters. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 600000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open TwoLoop.Return
open Ward Shield.RollingNoise.Six
open Shield.Alarm Residual.Touch
open Modulation

variable (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {B C γ ℓ t s : ℝ} {E : Set Ω} {δ : ℝ} {y : Contact Ω δ}

open Set Critical.Shape TwoLoop.Return.FinitePart
variable {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1)

theorem free_segment (γ : ℝ) :
    ∀ᵐ z ∂(P:Measure Ω), freeNoise (segment φ ψ u hu) W i γ z =
      ((1-u:ℝ):ℂ) • freeNoise φ W i γ z + (u:ℂ) • freeNoise ψ W i γ z := by
  filter_upwards [sample_segment φ ψ i.positive hu W] with z hz
  have he : shapeNoise φ ψ W i.ε u z =
      ((1-u:ℝ):ℂ) • φ.sample W i.ε z + (u:ℂ) • ψ.sample W i.ε z := by
    have hh (t : ℝ) (f : C(UnitTorus,ℂ)) : (t:ℂ) • f = t • f := by
      ext x
      simp only [ContinuousMap.smul_apply,Complex.real_smul,smul_eq_mul]
    rw [hh,hh,shapeNoise,sub_smul,one_smul,smul_sub]
    abel
  rw [freeNoise,hz,he]
  change (γ:ℂ) • torusMultiplicationCLM (L:=1) _ = _
  rw [map_add,map_smul,map_smul,smul_add,smul_comm (γ:ℂ),smul_comm (γ:ℂ) (u:ℂ)]
  rfl

theorem segment_source (h₁ : Source P E y (freeNoise φ W i γ) B γ ℓ γ)
    (h₂ : Source P E y (freeNoise ψ W i γ) B γ ℓ γ) :
    Source P E y (freeNoise (segment φ ψ u hu) W i γ) B γ ℓ γ := by
  have hs := y.positive
  have ha := sub_nonneg.mpr hu.2
  have hb := hu.1
  have he := ae_restrict_of_ae (s:=E) (free_segment φ ψ W i hu γ)
  constructor
  · intro x
    refine (((h₁.action x).scale ha).add ((h₂.action x).scale hb)).mono (le_of_eq (by ring)) ?_
    filter_upwards [he] with z hz
    rw [hz,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hs.le).trans_eq ?_
    rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
    ring
  · refine ((h₁.operator.scale ha).add (h₂.operator.scale hb)).mono (le_of_eq (by ring)) ?_
    filter_upwards [he] with z hz
    rw [hz]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hs.le).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (norm_smul_le ((1-u:ℝ):ℂ) (freeNoise φ W i γ z))
      (norm_smul_le (u:ℂ) (freeNoise ψ W i γ z))) hs.le).trans_eq ?_
    rw [Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
    ring
  · intro x x'
    refine (((h₁.pairing x x').scale ha).add ((h₂.pairing x x').scale hb)).mono
      (le_of_eq (by ring)) ?_
    filter_upwards [he] with z hz
    rw [hz,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply,inner_add_right,inner_smul_right,inner_smul_right]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hs.le).trans_eq ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
    ring
  · intro z f g
    rw [freeNoise,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      inner_smul_left,inner_smul_right,Complex.conj_ofReal,torusMultiplication_symmetric _
        (fun x => Complex.conj_eq_iff_im.mpr ((segment φ ψ u hu).sample_real W i.ε z x))]

end Critical.Trajectory.FirstContact.Outer.Start
end