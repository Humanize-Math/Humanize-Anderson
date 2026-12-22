import PaperAlignment.CommonRecenterMode

/-! Stability of low modes under a change of measurement, using the same physical test basis. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonRecenterKernelMeanUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open TwoLoop.Return.Difference.Fourth
variable {G : KineticMatrix}

local instance commonRecenterKernelMeanProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {hσ : 0 < σ} {hu : σ ≤ 1}





theorem difference_mean (P : ProbabilityMeasure Ω) {y z : Contact (Space Ω) β}
    (hσ : 0 < σ) (hu : σ ≤ 1) (p : Pair) {B : ℝ}
    (h : ∀ w, ‖paperHeatEntry y hσ hu w p - paperHeatEntry z hσ hu w p‖ ≤ B) :
    ‖sampleMean P y hσ hu p - sampleMean P z hσ hu p‖ ≤ B := by
  have hi := ((legEntry_integrable y (leg y.a hσ hu y.positive) p P).sub'
    (legEntry_integrable z (leg z.a hσ hu z.positive) p P)).norm
  refine (sample_difference P y z hσ hu p).trans
    ((integral_mono hi (integrable_const B) h).trans_eq ?_)
  rw [integral_const,measureReal_univ_eq_one,one_smul]

theorem interpolate_norm {D ε d : ℝ} {a b : ℂ} (he : 0 ≤ ε) (hD : 0 ≤ D)
    (hC : 0 ≤ C) (h : ‖a-b‖ ≤ D*ε) (ha : ‖a‖ ≤ C*Real.exp (-γ*d))
    (hb : ‖b‖ ≤ C*Real.exp (-γ*d)) :
    ‖a-b‖ ≤ Real.sqrt (D*(2*C))*Real.sqrt ε*Real.exp (-(γ/2)*d) := by
  refine Reference.interpolate (C := 2*C) he (norm_nonneg _) hD h ?_ (by positivity)
  exact (norm_sub_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))


end Comparison
end Critical.Shield.Reset
