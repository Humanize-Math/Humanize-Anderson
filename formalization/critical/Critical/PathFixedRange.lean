import Critical.PathFixedExit
import Critical.PathFixedPrefix
import Critical.JointResult

/-! All restrictions on clipping precede the choice of trajectory,
of the shooting constants, and of the recorded points. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (q : Chart) {β B K : ℝ} (s : Seed.Plan β) (m : Method s.setup)

variable {r L : ℝ} (d : LocalPlan r)

structure FixedRange (L B : ℝ) : Prop where
  positive : 0 < B
  exits : ExitRange φ W d.s.β B
  seeds : SeedRange φ (Seed.copy W 0) d.s.β L B
  available : ∀ (s : Seed.Plan d.s.β) (m : Method s.setup), m.ReadyBasis φ (L+1) B →
    ∀ᶠ j in atTop, ∀ p : Record.Point (scale j) L, Method.Available W φ d s m p B
  averages : ∀ {s : Seed.Plan d.s.β} (m : Method s.setup), m.ReadyBasis φ (L+1) B →
    ∀ᶠ N in atTop, ∀ i : Cutoff, N ≤ i.length → i.length ≤ 2*N →
      Record.Corridor i.length i →
      ∀ (c : ℝ) {G : KineticMatrix} (hG : matrixCube G (1/8)),
      |c-1| ≤ (L+1)/i.ε^2 → Seed.Principal (matrixKinetic G hG) →
      Alarm.LocalAverages W φ m (L+1) B N i c hG

theorem fixed_range [StandardBorelSpace Ω] [Nonempty Ω]
    (hL : 0 ≤ L) (hp : 63 ≤ d.power) :
    ∀ᶠ B in atTop, FixedRange φ W d L B := by
  filter_upwards [eventually_gt_atTop 0,exit_range φ W d.s.β,
    seed_range (β := d.s.β) φ (Seed.copy W 0) hL,Method.available W φ d hL hp,
    Method.averages W φ] with B hb hx hs ht ha
  exact ⟨hb,hx,hs,ht,fun m => ha m (add_nonneg hL zero_le_one)⟩

end Critical.Trajectory.Chart
