import Critical.TransitArcCellChordLink
import Critical.TangentThirdMerge
import Critical.ResidualSplit

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance firstCellCombinationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance firstCellCombinationTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
local notation "Zₐ" => Tape 0
variable {R : ℝ} {x y : UnitTorus} {T₀ : Ω → Zₐ}
variable {V S W : Zₐ → Op}


variable {S₀ S₁ : Op} {L₀ L₁ Q Y : Zₐ → Op} {J U₀ δ ε : ℝ}

open LinearFlow.Meter


variable {d e : Modes.Sample Zₐ} {t : ℝ} {a l : Coordinates.Kinetic}
    {M M' : KineticMatrix}

def fourPrice (B C : ℝ) :=
  let E := 256*B^2*C
  E+E+E+E

theorem local_four (hw : 0 < w) (hd : 8 ≤ D) (hm : Measurable T₀)
    (hv : PatchPotential V w B) (hu : PatchPotential W w B)
    (hy : PatchPotential (cellDiff r V W) w B)
    (h₁ : PatchLink L₁ w C κ) (h₀ : PatchLink L₀ w C κ)
    (hq : PatchLink (cellDiff r L₁ L₀) w C κ)
    (hj : PatchLink Q w C κ)
    (he : ∀ f g z, localEntry T f g z =
      localEntry (cellDiff r (cellForm V L₁ V) (cellForm W L₀ W)) f g (T₀ z) -
        localEntry (cellForm W Q W) f g (T₀ z)) :
    Local P T₀ (localEntry T) w (fourPrice B C) D κ := by
  have ha := h₁.local_entry (P:=P) hy hv hw hd hm
    (Y:=cellForm (cellDiff r V W) L₁ V ∘ T₀) (fun _ => rfl)
  have hb := hq.local_entry (P:=P) hu hv hw hd hm
    (Y:=cellForm W (cellDiff r L₁ L₀) V ∘ T₀) (fun _ => rfl)
  have hc := h₀.local_entry (P:=P) hu hy hw hd hm
    (Y:=cellForm W L₀ (cellDiff r V W) ∘ T₀) (fun _ => rfl)
  have hd' := hj.local_entry (P:=P) hu hu hw hd hm
    (Y:=cellForm W Q W ∘ T₀) (fun _ => rfl)
  have hf := ha.combine hb (Z₀:=fun f g z =>
    localEntry (cellForm (cellDiff r V W) L₁ V) f g (T₀ z) +
    localEntry (cellForm W (cellDiff r L₁ L₀) V) f g (T₀ z)) (fun _ _ _ => rfl)
  have hh := hf.combine hc (Z₀:=fun f g z =>
    localEntry (cellDiff r (cellForm V L₁ V) (cellForm W L₀ W)) f g (T₀ z))
    (fun f g z => cell_sub r V W L₁ L₀ f g (T₀ z))
  exact hh.diff hd' he

end Residual
end Critical.Trajectory.FirstContact.Outer
