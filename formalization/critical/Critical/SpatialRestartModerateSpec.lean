import Critical.TangentQuarticUnion
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialModerateSpecFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialModerateSpecProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ σ γ : ℝ}




open Reset Method.MeanPath Deep

def ModerateVisits (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (a : Course (Space Ω) m)
    (o : Optic (Space Ω) β) (M s d : ℝ) (j : ℕ) (ν₀ : ℝ) :=
  (∃ h < a.r.k, m.padding φ a.i a.r h ≤ M^8*s) ∧
  ∀ y, ∃ E, Reads W φ a y (M^8*s) E ∧ (supply P).real E ≤ M^(-ν₀) ∧
    ∀ z ∉ E, ∀ x, dist x y ≤ s → Discount o a W j s d z x

def ModerateFlags (W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J K : ℝ) : Prop :=
  ∃ γ₁ : ℝ, 0 < γ₁ ∧
  ∀ o : Optic (Space Ω) β, o.γ ≤ γ₁ →
    ∃ D : ℝ, 0 < D ∧ ∀ {ν₀ : ℝ}, 0 < ν₀ → ν₀ ≤ 10 →
    ∀ᶠ M : ℝ in atTop, ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
      a.i.length = M → Method.AdmissibleRecord W₀ φ q m L B J a → Face a t j →
      Method.priorSafe a P j → Method.nearCap a P (K*a.i.variance)
        (coupling a.i.strength a.i.ε) j t →
      ∀ i, a.τ ≤ quarterTime t i → ModerateVisits W₀ φ a o M (stepRadius t i) (Real.sqrt (D*ν₀*Real.log M/M)) j ν₀

end Critical.Shield.Spatial.Quartic
