import Critical.TransitArcReplayPair

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcReplayResultInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcReplayResultSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


variable {u D : ℝ} {L : Coordinates.Kinetic}

variable {X : ℝ}

def replayQuotient (d e : Modes.Sample Ω) (a L : Coordinates.Kinetic) (t u : ℝ)
    (z : Ω) : Op :=
  ((u⁻¹:ℝ):ℂ) • (reaction e t (a+u • L) z - reaction d t a z)

def replayPrice (X : ℝ) := drivenPrice X (replayCost X X X) (8192*X)

theorem replayPrice_nonneg (hx : 0 ≤ X) : 0 ≤ replayPrice X := by
  unfold replayPrice drivenPrice replayCost replaySourcePrice
  positivity

namespace ReplayPair
variable (p : ReplayPair d e G G' a L w t δ B X u) (b : ReplayRate δ B C κ)
include p

theorem drive (z : Ω) (hh : 0 < h) (hu : h ≤ 1/X^3) (f : E₀) :
    ‖replayDrive p.safe (sourceChange p.safe e z u⁻¹) L h z f‖ ≤ replayCost X X X*‖f‖ := by
  have hx := p.pos
  have hm := p.relax.trans p.scale_bound
  exact replayDrive_bound p.safe hm p.small p.direction hh ((p.small_step hu).trans
    (by norm_num)) z (replay_source_estimate p.safe (hm.trans
      (mul_le_of_le_one_left hx.le p.unit_time)) (inv_ne_zero p.step.ne') hx.le hx.le
      p.cube p.cube' p.kinetic p.kinetic' p.speed p.base p.change z) f

theorem quotient_norm (z : Ω) :
    ‖replayQuotient d e a L t u z‖ ≤ w^2*replayPrice X := by
  have hx := p.pos
  exact driven_bound hx.le (by unfold replayCost replaySourcePrice; positivity : 0 ≤ replayCost X X X)
    (by positivity : 0 ≤ 8192*X) ((p.safe'.solve z).2.trans (p.relax.trans
      (p.scale_bound.trans (mul_le_mul_of_nonneg_right p.time hx.le))))
    (p.drive z p.step p.short) (replayDrive_eq p.safe p.safe' z)

include b in
theorem quotient_approx (z : Ω) :
    Approximable (replayQuotient d e a L t u z) w (replayPrice X) C κ (1/X^3) := by
  have hx := p.pos
  have hm := p.scale_bound.trans (mul_le_mul_of_nonneg_right p.time hx.le)
  have hc : B ≤ B+B := le_add_of_nonneg_right b.allowance
  refine driven_approx p.step hx.le (by unfold replayCost replaySourcePrice; positivity : 0 ≤ replayCost X X X)
    (by positivity : 0 ≤ 8192*X) ((p.safe'.solve z).2.trans (p.relax.trans hm))
    (p.drive z p.step p.short) (replayDrive_eq p.safe p.safe' z) ?_ ?_ ?_
  · intro y f hf
    exact b.rate p.width p.unit p.pi p.time p.cube z p.kinetic
      (fun {_ _} g hg => Prepared.mono (p.first z) hc g hg) (p.safe.relax p.relax) hf
  · intro y f hf
    exact b.rate p.width p.unit p.pi p.time p.cube' z p.kinetic'
      (fun {_ _} g hg => Prepared.mono (p.last z) hc g hg) (p.safe'.relax p.relax) hf
  intro h hh hu hs
  have hp : matrixCube (blend G G' (h*u⁻¹)) (1/8) :=
    fun i j => (blend_cube p.narrow p.speed hh (p.small_step hs) i j).trans (by norm_num)
  have he := p.perturbed hh hs hp
  refine ⟨_,_,?_,((he.solve z).2.trans hm),p.drive z hh hs,?_,?_⟩
  · intro y f hf
    refine b.rate p.width p.unit p.pi p.time hp z rfl ?_ he hf
    intro ψ k g hg
    exact Prepared.add (p.first z) (p.chord h hh hs z) g hg
  · exact replayDrive_diff p.safe (p.relax.trans p.scale_bound) p.small p.direction p.step
      hu ((p.small_step hs).trans (by norm_num)) z
  intro f
  have heq := replayDrive_eq p.safe he z f
  rw [replayDrive_source p.safe p.cube p.cube' p.kinetic p.kinetic' hh hp] at heq
  exact heq

include b in
theorem quotient_rapid (z : Ω) :
    Rapid (replayQuotient d e a L t u z) w (approxFee (replayPrice X) C (1/X^3)) (κ/2) := by
  have hx := p.pos
  intro y f hf
  exact Approximable.rapid (p.quotient_approx b z) p.width (replayPrice_nonneg hx.le)
    b.cost (by positivity) b.decay (p.quotient_norm z) hf

end ReplayPair
end Critical.LinearFlow.Meter
