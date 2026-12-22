import Critical.NodeReadout
import Critical.NodeNumerical

/-! The terminal reading is the only scalar identification needed
from the chart. The mesh can be chosen separately for every point. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology Readout Shield Shield.Method
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (d : LocalPlan (q.rate/2)) {B : ℝ} (s : Seed.Plan d.s.β) (m : Method s.setup)

def Identifies (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup) : Prop :=
  ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (x : ℝ), Tendsto i atTop (Cutoff.approach u) →
    Tendsto a atTop (𝓝 x) → ∀ᶠ j in atTop, ∀ᶠ n in atTop, q.Genuine (i n) (a n) j →
      let p := q.Mark (i n) (a n) j
      ∃ (r : Seed.Mesh s.setup (scale j) (Seed.micro (q.L+1) B p.i))
        (hn : 0 < (⌊p.i.length⌋₊:ℝ)),
        (q.testPoint (i n) (a n) j).reading (q.M j) = recordedValue W φ d s m p r hn

theorem identified (hs : q.SinglePath u)
    (hv : ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (x : ℝ),
      Tendsto i atTop (Cutoff.approach u) → Tendsto a atTop (𝓝 x) →
      ∀ᶠ j in atTop, ∀ᶠ n in atTop, q.Genuine (i n) (a n) j)
    (ha : q.Alarms φ W u B s m) (he : q.Identifies φ W u d B s m)
    (ht : ∀ᶠ j in atTop, ∀ p : Record.Point (scale j) q.L, Available W φ d s m p B) :
    q.LocalMeasurements φ (Seed.copy W 0) u := by
  refine ⟨d.linked s,?_⟩
  intro i a x hi hx
  have hn := q.numerical φ W u d s m hs ha hi hx ((q.model φ (Seed.copy W 0)).diverges.comp hi)
  filter_upwards [ht,hn,he i a x hi hx,hv i a x hi hx] with j h₁ h₂ h₃ h₄
  filter_upwards [h₂,h₃,h₄] with n hh hr hy
  obtain ⟨v,t⟩ := hh hy
  obtain ⟨r,h,hval⟩ := hr hy
  let p := q.Mark (i n) (a n) j
  intro z
  change ∃ layers : p.Layers φ (Seed.copy W 0) (d.linked s).C (d.linked s).s.β,
    Nonempty (LocalReading (d.linked s) p layers
      ((q.testPoint (i n) (a n) j).reading (q.M j)))
  rw [hval]
  exact Method.read W φ d s m p r (h₁ p) v t

end Critical.Trajectory.Chart
