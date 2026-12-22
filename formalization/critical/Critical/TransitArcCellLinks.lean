import Critical.TransitArcCellJet
import Critical.TransitArcCellVariation

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance firstCellLinksFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance firstCellLinksTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

def patchCap (B : ℝ) := max 4 (max 4259840 (shiftPrice B))

def patchPrice (B C : ℝ) :=
  max (4+C) (max (approxFee 4259840 C (1/32)) (approxFee (shiftPrice B) C (stepLimit B)))

def packagePrice (B C : ℝ) :=
  max (linkFee B (patchPrice B C) (1/4)) (travelFee B (patchCap B) (patchPrice B C))

theorem patchCap_min (B : ℝ) : 4 ≤ patchCap B := le_max_left _ _

theorem patchCap_pos (B : ℝ) : 0 ≤ patchCap B := (by norm_num : (0:ℝ) ≤ 4).trans
  (patchCap_min B)

theorem patchPrice_pos (B : ℝ) (hc : 0 ≤ C) : 0 ≤ patchPrice B C :=
  (show 0 ≤ 4+C by positivity).trans (le_max_left _ _)

theorem packagePrice_pos (hb : 0 ≤ B) (hc : 0 ≤ C) : 0 ≤ packagePrice B C := by
  have hp := patchPrice_pos B hc
  refine le_trans ?_ (le_max_left _ _)
  unfold linkFee; positivity

theorem rapid_package (hd : ShortBase d M t) (hs : ShortRate Z₀ w t C κ)
    (ha : ‖a‖ ≤ 1/8) (B : ℝ) (z : Z₀) :
    Rapid (reaction d t a z) w (patchPrice B C) (κ/2) := by
  have hn := hs.solve_bound (hd.secure hs.time ha) z
  intro x f hf
  exact Rapid.enlarge (Rapid.half (hd.rapid hs ha z) hs.positive hs.decay hn hs.cost
    (by norm_num)) (A:=patchPrice B C) (le_max_left _ _) hf

theorem package_base (hd : ShortBase d M t) (hs : ShortRate Z₀ w t C κ)
    (ha : ‖a‖ ≤ 1/8) (hv : PatchPotential d.V w B) :
    PatchLink (reaction d t a) w (packagePrice B C) (κ/2) :=
  (patch_link hv hs.positive (by norm_num : (0:ℝ) < 1/4) (patchPrice_pos B hs.cost)
    hs.small (hd.secure hs.time ha) (rapid_package hd hs ha B)).enlarge (le_max_left _ _)

theorem package_jet (hd : ShortBase d M t) (hs : ShortRate Z₀ w t C κ)
    (ha : ‖a‖ ≤ 1/32) (hl : ‖l‖ ≤ 1) (hv : PatchPotential d.V w B) :
    PatchLink (jetLink (reaction d t a) (screenJet t a l)) w (packagePrice B C) (κ/2) := by
  have hx : ‖a‖ ≤ 1/8 := ha.trans (by norm_num)
  have he := hd.secure hs.time hx
  have hm := (reaction_link he).meas
  have hn (z : Z₀) := (hs.solve_bound he z).trans (mul_le_mul_of_nonneg_left
    (patchCap_min B) (sq_nonneg _))
  refine PatchLink.enlarge (patch_three hv hv (PatchPotential.vanish hv.nn w) hs.positive
    (patchCap_pos B) (patchPrice_pos B hs.cost) ?_ hn ?_ (rapid_package hd hs hx B) ?_
    ((reaction_law he).jet (screenJet t a l))) (le_max_right _ _)
  · intro f
    simp only [jetLink,ContinuousLinearMap.mul_apply]
    exact measurable_operator_apply_random _ hm
      ((screenJet t a l).continuous.measurable.comp (hm f))
  · intro z
    exact (hd.control_jet hs ha hl z).1.trans (mul_le_mul_of_nonneg_left
      ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg _))
  intro z x f hf
  exact Rapid.enlarge (hd.rapid_jet hs ha hl z)
    (A:=patchPrice B C) ((le_max_left _ _).trans (le_max_right _ _)) hf

end Residual
end Critical.Trajectory.FirstContact.Outer
