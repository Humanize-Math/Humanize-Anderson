import Critical.AnnulusPowerDepth

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highEdgeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



def starter16 (o : Optic Z β) (C : ℝ) :=
  resolution16 o C + volumeFee o.ξ o.hi*C^16

theorem starter16_nn (o : Optic Z β) (C : ℝ) : 0 ≤ starter16 o C :=
  add_nonneg (resolution16_nn _ _) (mul_nonneg (volumeFee_pos _ _).le (by positivity))

theorem at_start16 (o : Optic Z β) (hs : Small s) (h : w^2 ≤ s^2)
    (hu : ‖u‖ ≤ C*w^2) :
    (cost16 s o.ξ u/s^2)^16 ≤ volumeFee o.ξ o.hi*C^16*w^4 := by
  have hw := hs.pos
  have hb := volumeFee_pos _ o.hi
  rw [div_pow,div_le_iff₀ (by positivity)]
  have he := (bounded_data16 hs o.hi u).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hu 16) (by positivity))
  have hl : w^28 ≤ s^28 := by simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg _) h 14
  have hh := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ volumeFee o.ξ o.hi*C^16*s^4*w^4)
  linarith only [he,hh]

theorem last_cost16 (o : Optic (Space Ω) β)
    (h : Channel a W₀ j (Real.exp t) M hG) (v : UnitTorusDomain)
    (hl : loss q (ticks a) ≤ 1/2) (hu : ‖v.val‖ ≤ C*Real.exp t^2)
    (hv : ‖(a.pre j).A z v‖ ≤ C) (hs : a.τ ≤ stage t i) :
    (cost16 (width t i) o.ξ v / (width t i)^2)^16 ≤
      starter16 o C * (Real.exp t^4 + mass16 (reads hG v t i)) := by
  have hw := mass16_nn (reads hG v t i)
  have hc := volumeFee_pos _ o.hi
  rcases Nat.eq_zero_or_pos i with hi|hi
  · subst i
    have hr := h.small.shrink (width_pos t 0) (width_le t 0)
    have hm : Real.exp t^2 ≤ width t 0 ^ 2 := by rw [width_sq,stage_top]; nlinarith
    exact (at_start16 o hr hm hu).trans (mul_le_mul
      (le_add_of_nonneg_left (resolution16_nn _ _)) (le_add_of_nonneg_right hw)
        (by positivity) (starter16_nn _ _))
  exact (resolve_cost16 o h v hl hv hi hs).trans (mul_le_mul
    (le_add_of_nonneg_right (by positivity : 0 ≤ volumeFee o.ξ o.hi*C^16))
    (add_le_add (by simpa only [← pow_mul] using
      pow_le_pow_left₀ (sq_nonneg _) (upper_width t hi) 2) le_rfl)
    (add_nonneg (by positivity) hw) (starter16_nn o C))

end Critical.Shield.Spatial.Quartic
