import Critical.TransitArcScalarRule
import Critical.TransitArcScalarBranches

noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology Function
open scoped FixedMass InnerProductSpace ComplexConjugate Classical
set_option maxHeartbeats 480000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}
variable {ι : Type} {A : ι → Ω → ℝ} {U : ι → ℝ → Random Ω}
    {F : ι → I → Random Ω}


namespace Ordered
variable [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure μ]
variable {B : Ω → ℝ} {Y : ℝ → Channels Ω}

def nodes (V : Channels Ω) (p q : ι → I) := fun i => V (p i) (q i)

def gain (μ : Measure Ω) (V : Channels Ω) (p q : ι → I) (k : I) := ∑ i,
  branch μ (nodes V p q) (V (p i) k) (V k (q i)) i

def pulse (μ : Measure Ω) (V : Channels Ω) (p q : ι → I) (k : I) := ∑ i,
  response μ (nodes V p q) (V (p i) k) (V k (q i)) i

/-- The hierarchy and its first variation on an arbitrary finite index type. -/
theorem source (h : Equation μ a t B Y) (p q : ι → I) :
    Trace a t (fun u => raw μ (nodes (Y u) p q)) (gain μ (Y t) p q) ∧
    Trace a t (fun u => linear μ (nodes (Y u) p q)) (pulse μ (Y t) p q) := by
  obtain ⟨h₁,h₂⟩ := equations h p q
  exact ⟨h₁.congr (fun k => Finset.sum_congr rfl fun i _ =>
    ordinary_branch μ (nodes (Y t) p q) _ _ i),
    h₂.congr (fun k => Finset.sum_congr rfl fun i _ =>
    marked_branch μ (nodes (Y t) p q) _ _ i)⟩

end Ordered
end Critical.Tangent.Cubic
