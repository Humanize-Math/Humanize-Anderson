import Critical.AnnulusPowerBoundary

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highLeakFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
open Alarm Readout Pulse Screen.CutHeat Reset Method.MeanPath Seed
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {L A N M ξ T τ w : ℝ} {q : Plan β} {m : Method q.setup}
  {r d η K ρ : ℝ} {a : Course (Space Ω) m}
  {z : Space Ω} {l : ℕ} {u : UV}
  {o : Optic (Space Ω) β} {hG : matrixCube G (1/8)}



def allowance16 (w δ m : ℝ) : ℝ := w^4+δ^16*(w^4+m)

theorem behind_bound16 (h : Channel a W₀ j w M hG)
    (hs : Small s) (hk : 0 < κ) (hw : s ≤ r) (v : UnitTorusDomain)
    (hv : ‖(a.pre j).A z v‖ ≤ C) {R : ℝ} (hR : 0 ≤ R)
    (hu : (cost16 s κ v/s^2)^16 ≤ D*(r^4+R)) :
    cost16 s κ (behind a j s z v)^16 ≤
      pairFee16 1 1 (volumeFee κ hk * C^16) D * allowance16 r (leak q (ticks a)) R := by
  unfold allowance16
  have hh := behind_cost16 (z := z) (κ:=κ) h hs.pos v
  refine pair_bound16 (u:=cost16 s κ ((a.pre j).A z v)) (v:=leak q (ticks a) * (cost16 s κ v/s^2))
    (cost16_nn _ _ _) (by simpa only [one_mul] using hh) ?_ ?_
  · exact (domain_fee16 hs hk hw hv).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (mul_nonneg (volumeFee_pos _ hk).le (by positivity)))
  · have hD : 0 ≤ D := nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ (cost16 s κ v/s^2)^16).trans hu)
      (by have := hs.pos.trans_le hw; positivity)
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ leak q (ticks a)^16)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hD

end Critical.Shield.Spatial.Quartic
