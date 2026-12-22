import PaperAlignment.CommonRecenterUniform

/-! Stability of low modes under a change of measurement, using the same physical test basis. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonRecenterBoundUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open TwoLoop.Return.Difference.Fourth
variable {G : KineticMatrix}

local instance commonRecenterBoundProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {hσ : 0 < σ} {hu : σ ≤ 1}





/-- The responses at the two measurements are first evaluated using
the same physical test basis. -/
theorem reference_modes (P : ProbabilityMeasure Ω) (hβ : 0 < β) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {y : Contact (Space Ω) β} {t ε : ℝ},
      PreparedEntry y t → Shield.Spatial.Small (Real.exp t) →
      ∀ p v : Reference y, 0 ≤ ε → (∀ i j, |p.G i j - v.G i j| ≤ ε) →
      ∀ i j, |TwoLoop.Physical.matrix (diagonalMean P p.changed) i j -
        TwoLoop.Physical.matrix (diagonalMean P v.changed) i j| ≤ K*Real.sqrt ε := by
  obtain ⟨B,γ,L,hγ,hL,h⟩ := reference_short P hβ
  obtain ⟨K,hK,hf⟩ := difference_uniform (β := β/2) P hγ hL
  refine ⟨K,hK,?_⟩
  intro y t ε hy hs p v he hd
  obtain ⟨hp,hv,hd'⟩ := h hy hs p v he hd
  obtain ⟨G,hG,ha,ht,_⟩ := hy
  have hr := Real.exp_pos t
  have hr' : Real.exp t^2 ≤ 1 := pow_le_one₀ hr.le hs.unit
  have he' : y.a.ω = matrixSymbol G := congrArg HeatSymbol.ω ha
  have ht₁ : p.changed.S = y.S := rfl
  have ht₂ : v.changed.S = y.S := rfl
  have h₀ : p.changed.a.ω = y.a.ω := rfl
  have h₁ : v.changed.a.ω = y.a.ω := rfl
  exact @hf p.changed v.changed (Real.exp t) B (Real.sqrt ε) hp hv
    (Real.sqrt_nonneg ε) hd' hr hr' (ht₁.trans ht) (ht₂.trans ht₁.symm)
    G hG (h₀.trans he') (h₁.trans he')

end Comparison
end Critical.Shield.Reset
