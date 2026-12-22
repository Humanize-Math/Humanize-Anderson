import Critical.AnnulusFrozenTrials
import Critical.LocalUpperEvents

/-! Local upper events for the selector-driven sequence of decisions. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance annulusFrozenEventsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

open scoped Topology
namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n)

local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) s.pos)

theorem frozen_upper_events {L B : ℝ} (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℝ in atTop, ∀ i : Cutoff, N ≤ i.length →
      ∀ (r : Mesh s N (micro L B i)) (c : ℝ) (d : Kinetic)
        {G : KineticMatrix} (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ)),
      |c-1| ≤ L/i.ε^2 → d.D = (matrixKinetic G hG).D → Seed.Principal d →
      Nonempty (m.UpperEvents W φ i r B c d (matrixHeat G hG) hn K) :=
  m.upper_events W φ h hl hb

end Method
end Critical.Shield
