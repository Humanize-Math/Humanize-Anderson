import Critical.TransitResetCount

noncomputable section
namespace Critical.RealAxis
open PAM4D FixedMass MeasureTheory Filter Set Topology
open scoped NNReal FixedMass
local instance transitResetSampleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {a b N C r V : ℝ} {μ ν ρ : Law}


/-- Only the measured values at the points of the arc are identified
with the actual resolvents. Their local extensions may be different
for different test functions. -/
theorem LawSteps.sampled (μ : ℝ → Law) (F : (Fourier → ℝ) → ℝ → ℝ)
    (hab : a ≤ b) (hN : 1 ≤ N) (hv : 0 ≤ V)
    (hs : ∀ t ∈ Icc a b, ∃ d : Anchor φ W, d.law = μ t ∧ d.sized N C r ∧
      ∀ f, Controlled N f → d.average f = F f t)
    (hl : ∀ f : Fourier → ℝ, Controlled N f → Trajectory.Slow (F f) a b V)
    (hcost : V*(b-a) ≤ C*Real.exp (-5*r*N)) :
    LawSteps φ W (μ b) (μ a) N C r 1 := by
  have he (t : ℝ) := hs _ (retreat_mem hab t)
  choose d hd hs' he' using he
  have hh (f : Fourier → ℝ) (hf : Controlled N f) :
      Secant.Motion (fun t => (d t).average f) (V*(b-a)) := by
    rw [show (fun t => (d t).average f) = fun t => F f (retreat a b t)
      from funext (fun t => he' t f hf)]
    exact retreat_motion hab (hl _ hf) hv
  let l : Arc φ W := ⟨d,N,hN,V*(b-a),hh⟩
  refine single l ?_ ?_ ⟨rfl,hs' 0,hs' 1,hcost⟩
  · exact (hd 0).trans (congrArg μ retreat_zero)
  exact (hd 1).trans (congrArg μ retreat_one)

end Critical.RealAxis
