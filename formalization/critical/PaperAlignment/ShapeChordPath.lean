import PaperAlignment.ShapeChordNative
import PaperAlignment.ShapeChordRay

/-! A path at a fixed reference for any chosen direction.  The
reference stays admissible along the whole sequence. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordPathOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 100000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

open Shield.Reset LinearFlow
local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1
local notation "t₀" => RealAxis.HeatSymbol.time (-y)
variable (h : (F.pinned r₀).Room w)
local notation "c₀" => h.contact p.bound p.arc


local notation "E₀" => h.safe (k₀)


def anchoredRef (g : (F.pinned r₁).Room u)
    (hg : ∀ i j, |g.data.G i j - h.data.G i j| ≤ β/256) :
    Shield.Reset.Reference (g.contact (reroute p r₁).bound (reroute p r₁).arc) :=
  ⟨h.data.G,h.cube,g.data.G,g.cube,rfl,hg⟩

theorem anchor_near (g : (F.pinned r₁).Room u)
    (hg : dist u.2.1.2.2 w.2.1.2.2 ≤ β/256) :
    ∀ i j, |g.data.G i j - h.data.G i j| ≤ β/256 := by
  have hm : g.data.G = G u.2.1 := (values _ _ g.inside).2.2
  have he : h.data.G = G w.2.1 := (values _ _ h.inside).2.2
  intro i j
  rw [hm,he,Trajectory.Body.G,Trajectory.Body.G,Matrix.of_apply,Matrix.of_apply,
    add_sub_add_left_eq_sub,← Real.dist_eq]
  exact (dist_le_pi_dist _ _ (Trajectory.Body.index i j)).trans hg

end ShapeGauges
end Critical.Shield.Method.Vary
end