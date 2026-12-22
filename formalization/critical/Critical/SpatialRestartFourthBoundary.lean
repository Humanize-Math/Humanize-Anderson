import Critical.SpatialRestartFourthFees

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticBoundaryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def pairFee (a b C D : ℝ) := 8*a^4*C + 8*b^4*D

theorem pairFee_nn (a b : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) : 0 ≤ pairFee a b C D :=
  by unfold pairFee; positivity

theorem pair_bound {u v R r p q : ℝ} (hr : 0 ≤ r) (h : r ≤ p*u+q*v)
    (hu : u^4 ≤ C*R) (hv : v^4 ≤ D*R) : r^4 ≤ pairFee p q C D * R := by
  refine (pow_le_pow_left₀ hr h 4).trans ((sum_fourth _ _).trans ?_)
  rw [mul_pow,mul_pow,←mul_assoc,←mul_assoc 8]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 8*p^4))
    (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 8*q^4))).trans_eq (by unfold pairFee; ring)

def resolution (o : Optic Z β) (C : ℝ) :=
  pairFee (2*(6*o.C/β)) (2*(2/β)) ((volumeFee o.ξ o.hi)^2) (volumeFee o.ξ o.hi*C^4)

theorem resolution_nn (o : Optic Z β) (C : ℝ) : 0 ≤ resolution o C :=
  pairFee_nn _ _ (sq_nonneg _) (mul_nonneg (volumeFee_pos _ _).le (by positivity))

theorem resolve_cost (o : Optic (Space Ω) β)
    (h : Channel a W₀ j (Real.exp t) M hG) (v : UnitTorusDomain)
    (hl : loss q (ticks a) ≤ 1/2)
    (hv : ‖(a.pre j).A z v‖ ≤ C) (hi : 1 ≤ i) (hs : a.τ ≤ stage t i) :
    (cost (width t i) o.ξ v / (width t i)^2)^4 ≤
      resolution o C * (Real.exp t^4 + mass (reads hG v t i)) := by
  have hr := h.small.shrink (width_pos t i) (width_le t i)
  have he : a.τ ≤ width t i ^ 2 := by rw [width_sq]; linarith only [hs,stage_pos t i]
  have hw := upper_width t hi
  have hp := cost_recovered (z:=z) o h hr he hw v hl
  rw [← readL2 h v i,mul_add,←mul_assoc,←mul_assoc 2] at hp
  have hm : width t i ≤ Real.exp t :=
    le_of_sq_le_sq hw (Real.exp_pos _).le
  refine pair_bound (div_nonneg (cost_nn _ _ _) (sq_nonneg _)) hp ?_ ?_
  · exact (free_cost hr o.hi (reads hG v t i)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (sq_nonneg _))
  · exact (domain_fee hr o.hi hm hv).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mass_nn _))
        (mul_nonneg (volumeFee_pos _ _).le (by positivity)))

end Critical.Shield.Spatial.Quartic
