import PaperAlignment.CommonShiftConstant
import PaperAlignment.CommonShiftNorm
import PaperAlignment.CommonShiftPair

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonShiftVarTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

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

open Decay Decay.MatrixLine Trajectory.FirstContact.Contact
open Alarm.OffBall.Collar
variable {Ξ : Type} [MeasurableSpace Ξ]

open Stay.Source.EndpointKernel Cluster

local notation "Quad" => (UnitTorus × UnitTorus) × (UnitTorus × UnitTorus)
variable {L c w : ℝ} {K₀ : Tape j → Pair → ℂ}

open ProbabilityTheory

open Topology
variable {hσ : 0 < σ} {hu : σ ≤ 1} 

local instance commonShiftVarTorusProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {μ : Measure Ξ} [IsProbabilityMeasure μ] {F H : Ξ → Pair → ℂ}
local notation "ν₄" => (Measure.prod ρ ρ)


variable {d θ : ℝ}

theorem shift_price (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hprof : m.Profiles) (hθ : 0 ≤ θ) (ht : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ M in atTop,
    ∀ (s : Gauge W φ m B M) {J : ℝ} {x : Trajectory.Body} {i : ℕ} {t : ℝ}
      {y : Contact (Space Ω) β},
      Trajectory.Body.Safe β J M x → Face (s.sample x) t i → Solution (s.sample x) i t y →
      y.S ≤ 1 → y.a.ω = matrixSymbol (G x) →
      ∀ p p' : Reference y, ∀ {d : ℝ}, 0 ≤ d → (∀ i j, |p.G i j-p'.G i j| ≤ d) →
      variance (p.measureAt p.G 0 - p'.measureAt p'.G 0) (supply P) ≤ C*(d^θ)^2 := by
  obtain ⟨A,γ,hA,hγ,h⟩ := delta_fall W φ m B hprof zero_lt_one le_rfl hθ ht
  obtain ⟨U,hU,hu⟩ := variance_norm (μ := supply P) hγ
  refine ⟨A*U,by positivity,?_⟩
  filter_upwards [h] with M hm
  intro s J x i t y hx hf hy hs ha p v d hd hh
  have he : y.S = Real.exp t^2 := by rw [←hy.time]; rfl
  have hi := difference_mixed (hσ := zero_lt_one) (hu := le_rfl) p v hs hd hh
  have hj := hm s hx hf hy hs p v hd hh
  have hk := (constant_meas p.changed).sub (constant_meas v.changed)
  have hl : y.a.ω 0 = 1 := by rw [ha,zero_symbol]
  rw [measure_zero p hx.matrix ha,measure_zero v hx.matrix ha]
  exact (hu (Real.exp_pos t) he (mul_nonneg hA (sq_nonneg _)) hk hi hj
    (mass_difference (hσ := zero_lt_one) (hu := le_rfl) p v hl)).trans_eq (by ring)

end Comparison
end Critical.Shield.Reset
