import Critical.TangentThirdPolar

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3BlendFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3BlendTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}


open Modulation ProbabilityTheory
namespace Residual
open Tangent.Cubic (avg)
local notation "τ₃" => Tangent.Cubic.triple
variable {Z F G J : Ω → ℂ} {L E t w : ℝ}

open Shield.Method Shield.Method.Paths
open Tangent.Cubic (triple_swap triple_tail)
variable {j : ℕ} {S : Ω → Tape j} {x y z u v k : UnitTorus} {R ρ κ : ℝ}

open Shield.Alarm.Mass Start
local notation "I" => PAM4D.Grid 4
local notation "e" => torusOperatorMode 1
variable {p : Seed.Cover w} {U V Q T : Ω → Op}

open Tangent.Cubic (Price weight)
variable {χ : I → I → Ω → ℂ} {K : Op}


variable {a b : ℝ} {ν : I → I → Ω → ℂ}

omit [MeasurableSpace Ω] in
theorem note_mix (a b : ℝ) (U V : Ω → Op) (i j : I) :
    note (a • U - b • V) i j = a • note U i j - b • note V i j := by
  ext1 z
  simp only [note,Pi.sub_apply,Pi.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,inner_sub_right,← Complex.coe_smul,inner_smul_right,smul_eq_mul]

omit [MeasurableSpace Ω] in
theorem bridge_mix (a b : ℝ) (U V Q : Ω → Op) (i j : I) :
    bridge (a • U - b • V) Q K i j = a • bridge U Q K i j - b • bridge V Q K i j ∧
    bridge Q (a • U - b • V) K i j = a • bridge Q U K i j - b • bridge Q V K i j := by
  constructor <;> ext1 z <;>
    simp only [bridge,Pi.sub_apply,Pi.smul_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,map_sub,map_smul,
      inner_sub_right,← Complex.coe_smul,inner_smul_right,smul_eq_mul]

theorem wick_mix (h : Insertable P K V V) (hu : Insertable P K V U)
    (ht : Insertable P K V T) (a b : ℝ) (i j r v q l : I) :
    WickSlot P K V (a • U - b • T) i j r v q l =
      a • WickSlot P K V U i j r v q l - b • WickSlot P K V T i j r v q l := by
  have hh := bridge_mix (K:=K) a b U T V i j
  unfold WickSlot
  rw [note_mix,hh.1,hh.2,
    (hu.left i j).blend_right (ht.left i j) (h.tone r v) (h.tone q l),
    (hu.right i j).blend_right (ht.right i j) (h.tone r v) (h.tone q l),
    (hu.tone i j).triple_blend (ht.tone i j) (h.tone q l) (h.left r v),
    (hu.tone i j).triple_blend (ht.tone i j) (h.tone r v) (h.left q l)]
  simp only [smul_add]
  abel

theorem leading_mix (h : Insertable P K V V) (hu : Insertable P K V U)
    (ht : Insertable P K V T) (a b : ℝ) :
    WickLeading P K V (a • U - b • T) =
      a • WickLeading P K V U - b • WickLeading P K V T := by
  ext1 i
  simp only [WickLeading,wick_mix h hu ht a b,Pi.sub_apply,Pi.smul_apply,smul_add]
  abel

theorem assembled_mix (h : ∀ i j, InFourth P (note U i j))
    (hf : ∀ i j, InFourth P (χ i j)) (hg : ∀ i j, InFourth P (ν i j)) (a b : ℝ) :
    assembled P U (a • χ - b • ν) =
      a • assembled P U χ - b • assembled P U ν := by
  ext1 i
  simp only [Pi.smul_apply,Pi.sub_apply,assembled]
  rw [(hf 0 0).triple_blend (hg 0 0) (h 0 i) (h i 0),
    (hf 0 i).triple_blend (hg 0 i) (h 0 0) (h i 0),
    (hf i 0).triple_blend (hg i 0) (h 0 0) (h 0 i)]
  simp only [smul_add]
  abel

end Residual
end Critical.Trajectory.FirstContact.Outer
