import Critical.TangentThirdCells
import Critical.OriginTouchTrialPort

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3MergeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3MergeTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Touch
variable {U₀ V₀ Z₀ : H → H → Ω → ℂ}
theorem Local.combine (h : Local P S U₀ w A D κ) (k : Local P S V₀ w B D κ)
    (he : ∀ f g z, Z₀ f g z = U₀ f g z + V₀ f g z) :
    Local P S Z₀ w (A+B) D κ := by
  have ht (R) : toll w (A+B) κ R = toll w A κ R + toll w B κ R := by unfold toll;ring
  constructor
  · intro x x' f g R hf hg hr hx
    rw [funext (he f g),ht]
    exact (h.far hf hg hr hx).add (k.far hf hg hr hx)
  intro x x' f g R hf hg hr hx
  obtain ⟨F,hF,hu⟩ := h.short hf hg hr hx
  obtain ⟨G,hG,hv⟩ := k.short hf hg hr hx
  refine ⟨fun z => F z+G z,hF.add hG,?_⟩
  have hz (z) : Z₀ f g z-patched S x R (fun z => F z+G z) z =
      U₀ f g z-patched S x R F z+(V₀ f g z-patched S x R G z) := by
    rw [he]; unfold patched; ring
  simp_rw [hz,ht]
  exact hu.add hv


variable {S' : Ω → Tape (j+1)} {π : Tape (j+1) → Tape j}

theorem Local.pull (h : Local P (π ∘ S') U₀ w E D κ) (hp : Coordinate π) :
    Local P S' U₀ w E D κ := by
  refine ⟨h.far,?_⟩
  intro x y f g R hf hg hr hx
  obtain ⟨F,hF,hu⟩ := h.short hf hg hr hx
  exact ⟨F ∘ π,hF.comp hp.measurable,by simpa only
    [patched,Function.comp_apply,hp.patch] using hu⟩

theorem Local.same (h : Local P S U₀ w E D κ)
    (he : ∀ f g z, Z₀ f g z = U₀ f g z) : Local P S Z₀ w E D κ := by
  rw [show Z₀=U₀ from funext fun f => funext fun g => funext (he f g)]
  exact h

end Residual
end Critical.Trajectory.FirstContact.Outer
