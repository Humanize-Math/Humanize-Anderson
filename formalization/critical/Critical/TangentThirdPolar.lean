import Critical.TangentThirdDeviation

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3PolarFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3PolarTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


theorem InFourth.smul (h : InFourth P X) (r : ℝ) : InFourth P (r • X) := by
  obtain ⟨A,h⟩ := h
  have ha := h.lower
  refine ⟨‖r‖*A,Quart.dom (h.energy.scale (sq_nonneg ‖r‖))
    (by positivity) (h.meas.const_smul r) ?_ ?_⟩
  · rw [mul_pow]
  intro z
  simp only [Pi.smul_apply,norm_smul,mul_pow,le_refl]

theorem triple_smul (r : ℝ) :
    τ₃ μ (r • X) Y Z = r • τ₃ μ X Y Z := by
  simp only [Tangent.Cubic.triple,smul_mul_assoc,avg,Pi.smul_apply,integral_smul]
  simp only [Complex.real_smul]
  ring

theorem InFourth.triple_blend (h : InFourth P X) (hf : InFourth P F)
    (hy : InFourth P Y) (hz : InFourth P Z) (a b : ℝ) :
    τ₃ μ (a • X - b • F) Y Z = a • τ₃ μ X Y Z - b • τ₃ μ F Y Z := by
  rw [(h.smul a).triple_sub (hf.smul b) hy hz,triple_smul,triple_smul]

theorem InFourth.blend_right (h : InFourth P X) (hf : InFourth P F)
    (hy : InFourth P Y) (hz : InFourth P Z) (a b : ℝ) :
    τ₃ μ Y Z (a • X - b • F) = a • τ₃ μ Y Z X - b • τ₃ μ Y Z F := by
  rw [triple_tail,triple_swap,h.triple_blend hf hy hz,triple_swap,triple_tail,
    triple_swap (X:=F),triple_tail (X:=Y) (Y:=F)]

structure Insertable (P : ProbabilityMeasure Ω) (K : Op) (V Q : Ω → Op) : Prop where
  tone : ∀ i j, InFourth P (note Q i j)
  left : ∀ i j, InFourth P (bridge Q V K i j)
  right : ∀ i j, InFourth P (bridge V Q K i j)

theorem Leads.insertable (h : Leads P S p χ V Q K A L κ) :
    Insertable P K V Q := by
  refine ⟨fun i j => (h i j).2.first.finite,fun i j => (h i j).1,fun i j => ?_⟩
  simpa only [add_sub_cancel_left] using (h i j).2.second.sub (h i j).1

theorem Wipe.self_insertable (h : Wipe P S p U V K A L κ) :
    Insertable P K V V := by
  have hh (i j) : InFourth P (note V i j) ∧ InFourth P (bridge V V K i j) := by
    obtain ⟨c,hc⟩ := h i j
    exact ⟨hc.first.finite,hc.second⟩
  exact ⟨fun i j => (hh i j).1,fun i j => (hh i j).2,fun i j => (hh i j).2⟩

end Residual
end Critical.Trajectory.FirstContact.Outer
