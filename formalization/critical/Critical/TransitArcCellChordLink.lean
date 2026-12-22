import Critical.TransitArcCellLinks

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance firstCellChordLinkFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance firstCellChordLinkTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


variable {d e : Modes.Sample Z₀} {t : ℝ} {a l : Coordinates.Kinetic}
    {M M' : KineticMatrix}

theorem package_delta (hd : ShortBase d M t) (he : ShortBase e M' t)
    (hs : ShortRate Z₀ w t C κ) (ha : ‖a‖ ≤ 1/8)
    (hv : PatchPotential e.V w B) (hu : PatchPotential d.V w B) (hr : r ≠ 0)
    (hb : ∀ z, w^2*(|r| * ‖e.V z-d.V z‖) ≤ B)
    (hg : ∀ i j, |r| * |M' i j-M i j| ≤ 2) :
    PatchLink (cellDiff r (reaction e t a) (reaction d t a)) w
      (packagePrice B C) (κ/2) := by
  have hx := hd.secure hs.time ha
  have hy := he.secure hs.time ha
  have hn (z : Z₀) := (hs.solve_bound hy z).trans (mul_le_mul_of_nonneg_left
    (patchCap_min B) (sq_nonneg _))
  have hb' (z) := (mul_le_mul_of_nonneg_right hs.small
    (mul_nonneg (abs_nonneg r) (norm_nonneg (e.V z-d.V z)))).trans (hb z)
  refine PatchLink.enlarge (patch_three hv hu (hv.change hu hb) hs.positive
    (patchCap_pos B) (patchPrice_pos B hs.cost)
    (measurable_change (reaction_link hy).meas (reaction_link hx).meas r) hn ?_
    (rapid_package hd hs ha B) ?_ ((reaction_law hy).delta (reaction_law hx) r))
      (le_max_right _ _)
  · intro z
    exact (hd.chord he hs ha hv.nn hr hb' hg z).1.trans (mul_le_mul_of_nonneg_left
      ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg _))
  intro z x f hf
  exact Rapid.enlarge (hd.rapid_chord he hs ha hv.nn hr hb' hg z)
    (A:=patchPrice B C) ((le_max_right _ _).trans (le_max_right _ _)) hf

end Residual
end Critical.Trajectory.FirstContact.Outer
