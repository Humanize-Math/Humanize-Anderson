import Critical.SpatialRestartFourthLayer

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticLayerBoundFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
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


theorem extra_budget (o : Optic (Space Ω) β) (q : Plan β) (C : ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ {m : Method q.setup} {a : Course (Space Ω) m}
      {j i : ℕ} {t M : ℝ} {G : KineticMatrix} {hG : matrixCube G (1/8)} {z : Space Ω},
      Channel a W₀ j (Real.exp t) M hG → ∀ v : UnitTorusDomain,
      loss q (ticks a) ≤ 1/2 → ‖(a.pre j).A z v‖ ≤ C → 1 ≤ i → a.τ ≤ stage t i →
      four (extra o a j t z v i)^4 ≤ B*allowance (Real.exp t) (leak q (ticks a))
        (mass (reads hG v t i)) := by
  obtain ⟨B,hB,hb⟩ := jackets o
  let c := coating o.ξ B (pairFee 1 1 (volumeFee o.ξ o.hi*C^4) (resolution o C))
  let d := coating o.κ B (pairFee 1 1 (volumeFee o.κ o.hk*C^4)
    ((3*Real.exp o.ξ)^4*resolution o C))
  refine ⟨pairFee (expenseR o q) (expenseS o) c d,
    pairFee_nn _ _ (coating_nn _ _ (pairFee_nn _ _
      (mul_nonneg (volumeFee_pos _ _).le (by positivity)) (resolution_nn _ _)))
      (coating_nn _ _ (pairFee_nn _ _ (mul_nonneg (volumeFee_pos _ _).le (by positivity))
        (mul_nonneg (by positivity) (resolution_nn _ _)))),?_⟩
  intro m a j i t M G hG z h v hl hv hi hs
  have hr := h.small.shrink (width_pos t i) (width_le t i)
  have he := step_small h i
  have hw := le_of_sq_le_sq (upper_width t hi) (Real.exp_pos _).le
  have hh := resolve_cost o h v hl hv hi hs
  have hc := shifted_cost o he hr hh
  exact extra_fee o a j z v i
    (coat_fee (hb (spread t i).1 _ _) (behind_bound h hr o.hi hw v hv (mass_nn _) hh))
    (coat_fee (hb (le_refl _) _ _)
      (behind_bound h he o.hk ((spread t i).1.trans hw) v hv (mass_nn _) hc))

end Critical.Shield.Spatial.Quartic
