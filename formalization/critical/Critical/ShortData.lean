import Critical.RecordStationary
import Critical.ThirdBudget

/-! Section 13. Work at a specified physical band. The unit and small
damping chains have the same endpoints as operators on the Fourier domain. -/
noncomputable section
namespace Critical.ShortTest
open FixedMass PAM4D MeasureTheory Filter Topology Modes PositiveEnd
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a : ℝ} (b : Record.Band φ W N D ξ a) (p : Translates)
  (l : Loss) (δ B K b₀ : ℝ)

structure LocalData where
  evolution : Evolution b
  covariance : TerminalCovariant b
  gap : b.layers.δ = δ
  kinetic : b.layers.B = B
  count : (b.layers.k:ℝ) ≤ l.K*N
  sites : ∀ i < b.layers.k, ∀ t ∈ Set.Icc (0:ℝ) 1,
    l.Local (sigma b) b.β N (b.layers.layer i).t
      (traceMean (normalProduct P : Measure (Ω × ℝ))
        (((b.layers.layer i).layer (normalProduct P : Measure (Ω × ℝ))).level.Y N))
      (siteMean (normalProduct P : Measure (Ω × ℝ)) (b.layers.inverse (sigma b) i)) t
  Y : Ω × ℝ → ℝ
  shift : ℝ
  changed : Set (Ω × ℝ)
  measurable : MeasurableSet changed
  rare : (normalProduct P : Measure (Ω × ℝ)).real changed ≤ (N⁻¹)^12
  unchanged : ∀ ω ∉ changed, p.eval (PositiveEnd.inverse b ω) 0 - shift = Y ω
  X : Ω × ℝ → ℝ
  Q : Ω × ℝ → ℝ
  variance : ℝ
  terms : Third.Estimate (normalProduct P : Measure (Ω × ℝ)) X Q Y b.p.g variance N K b₀

variable {b p l δ B K b₀}
namespace LocalData
variable (h : LocalData b p l δ B K b₀)

def run (hc : l.amount (sigma b) b.β N (b.C*Real.exp (4*b.β*N)) ≤
    Real.exp (100*b.β*N)) :
    b.layers.Prefix (sigma b) b.layers.k (Real.exp (100*b.β*N)) where
  pos := Real.exp_pos _
  stop := le_rfl
  v := b.β
  hv := b.hβ
  join i hi ω := (h.evolution ω).choose.join i hi
  loss := l
  count := h.count
  small := hc
  sites := h.sites

end LocalData
end Critical.ShortTest
