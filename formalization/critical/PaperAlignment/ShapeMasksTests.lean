import Critical.AlarmPriorTests
import PaperAlignment.ShapeHighHeat

/-! Prefix tests for visits at independently chosen points of a single segment. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance maskVaryTests : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {active : UnitTorusMollifier → Course (Space Ω) m → ℕ → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {step : ∀ n, (v n).Retained} {M J : ℝ}


open Method.PointCut.Look (OnSegment)

structure Direct.VaryStart (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (χ : ℕ → UnitTorusMollifier) (L B : ℝ)
    (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (K : ℕ) where
  c : ℕ → ℝ
  regular : ∀ n, (v n).p.Born W (χ n) L B (c n)
  bounded : ∀ n, (v n).j ≤ K
  negligible : Tendsto (fun n => ((v n).p.i.ε)^2*(c n-1)) atTop (𝓝 0)

structure VaryTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ)
    (scope : Course (Space Ω) m → Prop) (active : UnitTorusMollifier → Course (Space Ω) m → ℕ → Prop) (J : ℝ) : Prop where
  origin : ∀ (χ : UnitTorusMollifier) (p : Course (Space Ω) m) (j : ℕ), active χ p j → p.Origin W χ L B
  family : Nonempty (Family m)
  bounded : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, (v n).Trusted) → ∀ {χ : ℕ → UnitTorusMollifier}, OnSegment χ φ ψ →
    (∀ n, active (χ n) (v n).p (v n).j) → (∀ n, (v n).site.microscopic) →
    ∀ K : ℕ, (∀ n, (v n).j ≤ K) →
      Nonempty (Reference v) ∧ Nonempty (Direct.VaryStart W χ L B v K)
  initial : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, (v n).Trusted) → ∀ {χ : ℕ → UnitTorusMollifier}, OnSegment χ φ ψ →
    (∀ n, active (χ n) (v n).p (v n).j) → (∀ n, (v n).site.microscopic) →
    Timing v → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ Nonempty (Reference (v ∘ ρ)) ∧
      Nonempty (Marks (v ∘ ρ) M J) ∧ ∃ b : Schedule (v ∘ ρ),
        Changes (v ∘ ρ) M b.a b.pos (fun n => siteRaw W (χ (ρ n)) (v ∘ ρ) b.left b.right n)
  later : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, (v n).Trusted) → ∀ {χ : ℕ → UnitTorusMollifier}, OnSegment χ φ ψ →
    (∀ n, active (χ n) (v n).p (v n).j) → (∀ n, ¬ (v n).site.microscopic) →
    Timing v → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ Nonempty (Reference (v ∘ ρ)) ∧
      Nonempty (Marks (v ∘ ρ) M J) ∧ ∃ step : ∀ n, ((v ∘ ρ) n).Retained,
        MassData step ∧ ∃ b : Schedule (v ∘ ρ),
          Changes (v ∘ ρ) M b.a b.pos (b.cutReading step)

end Critical.Shield.Alarm
