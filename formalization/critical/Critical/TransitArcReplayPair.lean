import Critical.TransitArcReplayDrive
import Critical.TransitArcReplayRapid

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcReplayPairInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcReplayPairSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


variable {u D : ℝ} {L : Coordinates.Kinetic}

variable {X : ℝ}

structure ReplayRate (δ B C κ : ℝ) : Prop where
  positive : 0 < δ
  allowance : 0 ≤ B
  cost : 0 ≤ C
  decay : 0 < κ
  rate : ∀ {w t : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
    t ≤ w^2 → ∀ {Ω : Type} [MeasurableSpace Ω] {G : KineticMatrix} (hG : matrixCube G (1/8))
      {d : Modes.Sample Ω} {a : Coordinates.Kinetic} (z : Ω),
      d.ref.D = (matrixKinetic G hG).D → Prepared (d.V z) w (B+B) →
      Secure d t a (t/(δ/2)) → Rapid (reaction d t a z) w C κ

theorem replay_rates (hd : 0 < δ) (hb : 0 ≤ B) : ∃ C κ, ReplayRate δ B C κ := by
  obtain ⟨C,κ,hC,hκ,h⟩ := replay_rapid (half_pos hd) (add_nonneg hb hb)
  refine ⟨C,κ,hd,hb,hC,hκ,?_⟩
  intro w t hw hu hπ ht Ω _ G hG d a z hD hv hs x f hf
  exact h hw hu hπ ht hG z hD hv hs hf

structure ReplayPair (d e : Modes.Sample Ω) (G G' : KineticMatrix) (a L : Coordinates.Kinetic)
    (w t δ B X u : ℝ) : Prop where
  large : 256 ≤ X
  lower : 0 < δ
  price : 1/(δ/2) ≤ X
  width : 0 < w
  unit : w ≤ 1
  pi : 2*Real.pi*w ≤ 1
  time : t ≤ w^2
  step : 0 < u
  short : u ≤ 1/X^3
  cube : matrixCube G (1/8)
  narrow : matrixCube G (1/32)
  cube' : matrixCube G' (1/8)
  kinetic : d.ref.D = (matrixKinetic _ cube).D
  kinetic' : e.ref.D = (matrixKinetic _ cube').D
  speed : ∀ i j, |u⁻¹| * |G' i j-G i j| ≤ 2
  base : ∀ z, ‖d.V z‖ ≤ X
  change : ∀ z, |u⁻¹| * ‖e.V z-d.V z‖ ≤ X
  first : ∀ z, Prepared (d.V z) w B
  last : ∀ z, Prepared (e.V z) w B
  chord : ∀ h : ℝ, 0 < h → h ≤ 1/X^3 → ∀ z,
    Prepared (((h*u⁻¹:ℝ):ℂ) • (e.V z-d.V z)) w B
  small : ‖a‖ ≤ 1/32
  direction : ‖L‖ ≤ 1
  safe : Secure d t a (t/δ)
  safe' : Secure e t (a+u • L) (t/δ)
  line : ∀ h : ℝ, 0 < h → h ≤ 1/X^3 → Secure d t (a+h • L) (t/δ)

namespace ReplayPair
variable (p : ReplayPair d e G G' a L w t δ B X u)
include p

theorem pos : 0 < X := lt_of_lt_of_le (by norm_num) p.large

theorem unit_time : t ≤ 1 := p.time.trans (pow_le_one₀ p.width.le p.unit)

theorem scale_bound : t/(δ/2) ≤ t*X := by
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left p.price p.safe.positive.le

theorem relax : t/δ ≤ t/(δ/2) :=
  div_le_div_of_nonneg_left p.safe.positive.le (half_pos p.lower) (half_le_self p.lower.le)

theorem small_step (hu : h ≤ 1/X^3) : h ≤ 1/64 := by
  have he : 64 ≤ X^3 := (by norm_num : (64:ℝ) ≤ 256^3).trans
    (pow_le_pow_left₀ (by norm_num) p.large _)
  exact hu.trans (one_div_le_one_div_of_le (by norm_num) he)

theorem charge (hu : h ≤ 1/X^3) : h*(16*X+X) ≤ δ/4 := by
  have hx := p.pos
  have hm := (div_le_iff₀ (half_pos p.lower)).mp p.price
  refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 16*X+X)).trans ?_
  rw [show 1/X^3*(16*X+X) = 17/X^2 by field_simp; ring,div_le_iff₀ (by positivity)]
  linarith only [p.large,mul_le_mul_of_nonneg_right hm hx.le]

theorem perturbed (hh : 0 < h) (hu : h ≤ 1/X^3)
    (hp : matrixCube (blend G G' (h*u⁻¹)) (1/8)) :
    Secure (combined d e (h*u⁻¹) hp) t (a+h • L) (t/(δ/2)) :=
  secure_combined (p.line h hh hu) p.unit_time p.lower p.cube p.kinetic p.speed
    p.base p.change hh (p.small_step hu) (p.charge hu) hp

end ReplayPair
end Critical.LinearFlow.Meter
