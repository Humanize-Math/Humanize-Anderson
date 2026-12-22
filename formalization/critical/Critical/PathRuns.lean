import Critical.PathResolve

/-! Selection order for the physical comparison. The parameters of
the short probe and the width are fixed first. The chart and all
displacements are chosen after the clipping and shooting constants. -/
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

  (u : ℝ) {α L ρ B : ℝ} (d : LocalPlan (α/2)) (hL : 0 < L)
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

def dimensions (q : Chart) (α : ℝ) (hL : 0 < L) : Chart :=
  { q with L := L, hL := hL.le, rate := α }

def Runs (hL : 0 < L) (B : ℝ) (r : Contact.Rates) : Prop :=
  ∃ᶠ R in atTop, ∀ b : MassBox φ, b.clip = B → b.B = R → 1 ≤ b.M →
    (∀ i, b.time i = Seed.micro (2+1) B i) →
    ∃ᶠ J in atTop, PositiveLimit W φ m 2 B J r ∧
      ∀ f, MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f →
      ∃ᶠ k in atTop, ∃ (q : Chart)
        (mesh : (q.dimensions α hL).RadialChoice d B s)
        (align : ℕ → Record.Box → Record.Box → ℝ),
        (q.dimensions α hL).PathTests φ W u d B J s m mesh align r k f

def MotionInputs (hL : 0 < L) : Prop :=
  ∃ H ≥ 0, ∃ᶠ B in atTop, ∃ (s : Seed.Plan d.s.β) (m : Method s.setup),
    d.s.β ≤ 10*s.δ ∧ s.δ ≤ d.s.β ∧ Nonempty (Alarm.Family m) ∧ 103 < m.H ∧
    m.ReadyBasis φ (2+1) B ∧ m.ReadyBasis φ (L+1) B ∧ |m.badRate|+12 ≤ H ∧
    ∃ᶠ l in atTop, PositiveLimit W φ m 2 B (Outer.threshold φ + 1) (rateAt l) ∧
      PositiveLimit W φ m L B (Outer.threshold φ + 1) (rateAt l) ∧
      Runs φ W u d s m hL B (rateAt l)

def MotionFamily : Prop :=
  ∃ ρ > 0, ∃ᶠ β in 𝓝[>] (0:ℝ),
    ∃ (α L : ℝ) (hL : 0 < L) (d : LocalPlan (α/2)),
      d.s.β = β ∧ 63 ≤ d.power ∧ ρ ≤ α ∧ 20*α ≤ 1 ∧ MotionInputs φ W u d hL

end Critical.Trajectory.Chart
