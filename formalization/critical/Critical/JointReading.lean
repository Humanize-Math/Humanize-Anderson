import Critical.LocalRefreshSample
import Critical.NodeData

/-! The terminal entry and its normalization in (UN). The mask in
this definition is the physical mask at the last mesh point. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (i : Cutoff) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n)
  {c₀ : ℝ} (e : Schedule c₀) (j : ℕ)

def rawMean : ℝ :=
  ∫ ω, observation e j (m.live W φ i r B c d a hn r.k).start.A 0 0 ω ∂(supply P)

def rawReading : ℝ :=
  -((e.β*scale j)^(1/4:ℝ))*(((e.data j).K⁻¹)^2 *
    (m.rawMean W φ i r B c d a hn e j - (e.data j).K))

end Critical.Shield.Method
