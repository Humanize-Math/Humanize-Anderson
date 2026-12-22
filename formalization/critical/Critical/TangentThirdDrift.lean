import Critical.TangentThirdFifth

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3DriftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3DriftTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

theorem InFourth.constant (c : ℂ) : InFourth P (fun _ => c) :=
  ⟨‖c‖,norm_nonneg _,measurable_const,sq_nonneg _,fun z => sq_nonneg _,
    measurable_const,integrable_const _,by simp⟩

theorem triple_const (c : ℂ) (X Y : Ω → ℂ) :
    τ₃ μ (fun _ => c) X Y = 0 := by
  simp only [Tangent.Cubic.triple, avg, Pi.mul_apply, integral_const,show (μ).real Set.univ = 1 by simp,
    one_smul,mul_assoc c,integral_const_mul]
  ring

theorem InFourth.constant_change (h : InFourth P X) (k : InFourth P Y)
    (l : InFourth P Z) (c : ℂ) :
    τ₃ μ (X+(fun _ => c)) Y Z = τ₃ μ X Y Z := by
  rw [h.triple_add (InFourth.constant c) k l,triple_const,add_zero]

theorem InFourth.both (h : InFourth P X) (k : InFourth P Y) (l : InFourth P Z) (a b : ℂ) :
    τ₃ μ X (Y+(fun _ => a)) (Z+(fun _ => b)) = τ₃ μ X Y Z := by
  rw [triple_swap,k.constant_change h (l.add (InFourth.constant b)),
    triple_tail,triple_swap,l.constant_change k h,triple_swap,triple_tail,triple_swap]

def Wipe (P : ProbabilityMeasure Ω) (T : Ω → Tape j) (p : Seed.Cover w)
    (U : Ω → Op) (V : Ω → Op) (K : Op) (A L κ : ℝ) :=
  ∀ a b, ∃ c : ℂ, Witnesses P T p (note U a b + (fun _ => c))
    (note V a b) (bridge V V K a b) A L κ

def Leads (P : ProbabilityMeasure Ω) (T : Ω → Tape j) (p : Seed.Cover w)
    (X : I → I → Ω → ℂ) (V Q : Ω → Op) (K : Op) (A L κ : ℝ) :=
  ∀ a b, InFourth P (bridge Q V K a b) ∧ Witnesses P T p (X a b) (note Q a b)
    (bridge Q V K a b + bridge V Q K a b) A L κ

theorem Wipe.finite {K : Op} (h : Wipe P S p U V K A L κ) (a b : I) :
    InFourth P (note U a b) := by
  obtain ⟨c,hc⟩ := h a b
  simpa only [add_sub_cancel_right] using hc.full.finite.sub (InFourth.constant c)

end Residual
end Critical.Trajectory.FirstContact.Outer
