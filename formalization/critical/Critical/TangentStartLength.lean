import Critical.TangentStartFree

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartLengthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartLengthTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {v a b d t p c γ : ℝ}

open Ward Shield.RollingNoise.Six
open scoped NNReal ENNReal
local notation "ν" => (volume : Measure UnitTorus)






variable {E : Set Ω} {δ : ℝ} {y : Contact Ω δ} {T : Ω → Op}
  {α ℓ : ℝ}
open Shield.Alarm Residual.Touch


open Modulation


variable {φ}

theorem log_source (d : JetSplit φ) (hg : 0 < γ) (hy : y.S ≤ 1) (hl : 0 ≤ ℓ)
    (ht : 0 < t) (he : i.ε^2/y.S ≤ 4/t^2)
    (h₁ : Source P E y (freeNoise d.up W i γ) B γ ℓ γ)
    (h₂ : Source P E y (freeNoise d.down W i γ) B γ ℓ γ)
    (h₃ : (d.a+d.b)*B ≤ C) (h₄ : 128*heatCap^2*logCost d ≤ C) :
    Source P E y (logSource W i d γ) C γ ℓ (γ/t^2) := by
  have ha := d.positive
  have hb := d.positive'
  have hs := y.positive
  constructor
  · intro x
    refine (((h₁.action x).scale ha.le).add ((h₂.action x).scale hb.le)).mono ?_
      (.of_forall fun z => ?_)
    · exact le_trans (le_of_eq (by ring))
        (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ γ*ℓ))
    · rw [logSource,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smul_apply]
      refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hs.le).trans_eq ?_
      rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg ha.le,
        Real.norm_of_nonneg hb.le]
      ring
  · refine ((h₁.operator.scale ha.le).add (h₂.operator.scale hb.le)).mono ?_
      (.of_forall fun z => ?_)
    · exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h₃ hl)
    · rw [logSource]
      refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hs.le).trans ?_
      refine (mul_le_mul_of_nonneg_left (add_le_add (norm_smul_le (d.a:ℂ) (freeNoise d.up W i γ z))
        (norm_smul_le (d.b:ℂ) (freeNoise d.down W i γ z)))
        hs.le).trans_eq ?_
      rw [Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg ha.le,Real.norm_of_nonneg hb.le]
      ring
  · intro x x'
    have hm (f : H) : Measurable fun z => logSource W i d γ z f :=
      ((free_meas d.up W i γ f).const_smul (d.a:ℂ)).sub
        ((free_meas d.down W i γ f).const_smul (d.b:ℂ))
    refine (Slots.valid W (log_slots W i d hg hs) hy hm x x').less ?_
    have hn := logCost_nn d
    calc
      _ ≤ 32*heatCap^2 * (logCost d * γ * (4/t^2)) := by gcongr
      _ = 128*heatCap^2*logCost d * (γ/t^2) := by ring
      _ ≤ _ := by gcongr
  · intro z f g
    simp only [logSource,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,h₁.symm,h₂.symm]

end Critical.Trajectory.FirstContact.Outer.Start
