import Critical.JointOffPhysical
import Critical.AnnulusFrozenTape

/-! No form, compressed score, localization constant or gap is
supplied as a separate input at individual physical layers. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology
local instance annulusFrozenTrialsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {β : ℝ} {s : Seed.Setup β} (m : Method s)

local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) s.pos)

theorem frozen_trials (h : m.Profiles) :
    ∃ K C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ᶠ N in atTop,
    ∀ {L B c : ℝ} (i : Cutoff) (r : Seed.Mesh s N (micro L B i)) (d : Kinetic)
      {G : KineticMatrix} (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ)),
      N ≤ i.length → 0 ≤ L → 0 < B → |c-1| ≤ L/i.ε^2 →
      d.D = (matrixKinetic G hG).D → Seed.Principal d →
      ∀ j < r.k, m.Trials i r B c d (matrixHeat G hG) hn j (10*s.δ) K C b :=
  trials m h

theorem frozen_decisions (h : m.Profiles) :
    ∃ M γ : ℝ, 0 < M ∧ 0 < γ ∧ ∀ᶠ N in atTop,
    ∀ {L B c : ℝ} (i : Cutoff) (r : Seed.Mesh s N (micro L B i)) (d : Kinetic)
      {G : KineticMatrix} (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ)),
      N ≤ i.length → 0 ≤ L → 0 < B → |c-1| ≤ L/i.ε^2 →
      d.D = (matrixKinetic G hG).D → Seed.Principal d →
      ∀ j < r.k, LocalAmounts m i r B c d (matrixHeat G hG) hn j M γ :=
  physical_decisions m h

end Critical.Shield.Alarm.OffBall.Collar
