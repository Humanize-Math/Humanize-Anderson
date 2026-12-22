import Critical.SpatialRestartFourthPrices
import Critical.SpatialTotalFourth

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialQuarticObjectiveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialQuarticObjectiveProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 145000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Deep Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ : ℝ} {ζ₀ : Depth}



/-- Discount failures are rare after averaging on a coarser scale. -/
def Concentrated (ζ₀ : Depth)
    (W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J K : ℝ) : Prop :=
  ∀ {σ : ℝ}, 0 < σ → σ ≤ 1/100 → ∃ γ₁ : ℝ, 0 < γ₁ ∧
  ∀ (o : Optic (Space Ω) β) {ξ : ℝ}, o.γ ≤ γ₁ → 0 ≤ ξ →
    ∃ D : ℝ, 1 ≤ D ∧
    ∀ᶠ M : ℝ in atTop, ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
      a.i.length = M → Method.AdmissibleRecord W₀ φ q m L B J a → Face a t j →
      Method.priorSafe a P j → Method.nearCap a P (K*a.i.variance)
        (coupling a.i.strength a.i.ε) j t →
      ∃ E, MeasurableSet E ∧ (Method.supply P).real E ≤ Real.exp (-9*(ζ₀.val*M)) ∧
        ∀ z ∉ E, ∀ n : ℕ, (∀ i ≤ n, a.τ ≤ stage t i) →
          Prices o t n ⌈D*Real.log M⌉₊ (payment o a W₀ j t (M^(-1/2+σ)) ξ z) (M^(-2+5*σ))

end Critical.Shield.Spatial.Quartic
