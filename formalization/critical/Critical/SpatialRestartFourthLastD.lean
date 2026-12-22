import Critical.SpatialRestartFourthLast

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticLastDFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def chargeD (o : Optic Z β) (q : Plan β) (C K : ℝ) :=
  pairFee 1 (64*(feeFactor q*q.setup.M+K))
    (16*(volumeFee o.ξ o.hi*C^4)) (starter o C)

theorem chargeD_nn (o : Optic Z β) (q : Plan β) (C K : ℝ) : 0 ≤ chargeD o q C K :=
  pairFee_nn _ _ (by have := volumeFee_pos _ o.hi; positivity) (starter_nn _ _)

theorem lastD (o : Optic (Space Ω) β)
    (h : Channel a W₀ j (Real.exp t) M hG) (v : UnitTorusDomain) (b : Bare a z K)
    (hl : loss q (ticks a) ≤ 1/2) (hu : ‖v.val‖ ≤ C*Real.exp t^2)
    (hv : ‖(a.pre j).A z v‖ ≤ C) (hs : a.τ ≤ stage t i) (hs' : width t i^2 ≤ 64*a.τ) :
    (cost (width t i) o.ξ ((matrixHeat G hG).D v))^4 ≤
      chargeD o q C K * (Real.exp t^4 + mass (reads hG v t i)) := by
  have hr := h.small.shrink (width_pos t i) (width_le t i)
  have hc := last_cost o h v hl hu hv hs
  have hh : cost (width t i) o.ξ ((a.pre j).A z v)^4 ≤
      16*(volumeFee o.ξ o.hi*C^4)*(Real.exp t^4+mass (reads hG v t i)) := by
    have := volumeFee_pos _ o.hi
    refine (domain_fee hr o.hi (width_le t i) hv).trans ?_
    have he := mul_le_mul_of_nonneg_left (mass_nn (reads hG v t i))
      (by positivity : 0 ≤ volumeFee o.ξ o.hi*C^4)
    linarith only [he]
  refine pair_bound (cost_nn _ _ _) ?_ hh hc
  rw [one_mul]
  have ht := lt_of_lt_of_le (Real.exp_pos _) h.plan.bottom
  have hk := b.nonneg ht
  have hf := feeFactor_pos q
  have hw := hr.pos
  have hm := q.setup.nonneg
  have hx := cost_nn (width t i) o.ξ v
  refine (full_cost h b v (width t i) o.ξ).trans (add_le_add le_rfl ?_)
  rw [←mul_div_assoc,div_le_div_iff₀ ht (by positivity)]
  exact (mul_le_mul_of_nonneg_left hs'
    (by positivity : 0 ≤ (feeFactor q*q.setup.M+K)*cost (width t i) o.ξ v)).trans_eq (by ring)

end Critical.Shield.Spatial.Quartic
