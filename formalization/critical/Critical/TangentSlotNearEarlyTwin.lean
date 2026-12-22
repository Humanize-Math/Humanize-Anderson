import Critical.TangentSlotNearEarly
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance slotNearEarlyTwinFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000
local notation "I" => PAM4D.Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {k : I} {C D r t : ℝ}
local notation "State" => Trajectory.Body
variable {Q : KineticMatrix}

open Cubic (Channels readings)
open Cubic.Warm

open Rings

variable {E P : ℝ} {x y : UnitTorus} {z z' : Z} {f g : H}

variable {a}

/-- Free derivative symmetry permits costing the small difference in the
unweighted norm on either of the two resolved legs. -/
theorem early_twin (v : State) (T U : Op) (hp : 1 ≤ P) (hE : 0 ≤ E)
    (hf' : EarlyLeg a z' f x r P E) (hg : EarlyLeg a z g y r P E)
    (h₁ : ‖a.G z f-a.G z' f‖ ≤ E/a.S) (h₂ : ‖a.G z g-a.G z' g‖ ≤ E/a.S)
    (hT : ∀ u : UnitTorusDomain, Alarm.Inside (u:H) y r → T (u:H) = U (u:H)) :
    ‖slotOutput a z v T f g-slotOutput a z' v U f g‖ ≤
      E/a.S*(4*‖kinetic v‖*(P/a.S^2)) +
        2*(P/a.S)*(E/a.S)*(‖T‖+‖U‖) := by
  let F := a.G z f
  let G := a.G z g
  let F' := a.G z' f
  let G' := a.G z' g
  have hs := a.positive
  have hp₀ := zero_le_one.trans hp
  have he (u : UnitTorusDomain) (hu : 2*‖torusFreeGenerator 1 u‖ ≤ P/a.S^2) :
      ‖kineticJet v u‖ ≤ 2*‖kinetic v‖*(P/a.S^2) := by
    refine (kineticJet_bound v u).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hu
      (by positivity : 0 ≤ 2*‖kinetic v‖))
  have hK : ‖⟪F,kineticJet v (lift a z g)⟫_ℂ -
      ⟪F',kineticJet v (lift a z' g)⟫_ℂ‖ ≤ E/a.S*(4*‖kinetic v‖*(P/a.S^2)) := by
    rw [show ⟪F,kineticJet v (lift a z g)⟫_ℂ - ⟪F',kineticJet v (lift a z' g)⟫_ℂ =
      ⟪F-F',kineticJet v (lift a z g)⟫_ℂ + ⟪kineticJet v (lift a z' f),G-G'⟫_ℂ by
        rw [inner_sub_left,inner_sub_right]
        change _ = _ + (⟪kineticJet v (lift a z' f),(lift a z g : H)⟫_ℂ -
          ⟪kineticJet v (lift a z' f),(lift a z' g : H)⟫_ℂ)
        rw [JetCut.kinetic_symm v (lift a z' f) (lift a z g),
          JetCut.kinetic_symm v (lift a z' f) (lift a z' g)]
        exact (sub_add_sub_cancel _ _ _).symm]
    exact (norm_add_le _ _).trans ((add_le_add
      ((norm_inner_le_norm _ _).trans (mul_le_mul h₁ (he _ hg.graph) (norm_nonneg _)
        (by positivity)))
      ((norm_inner_le_norm _ _).trans (mul_le_mul (he _ hf'.graph) h₂ (norm_nonneg _)
        (by positivity)))).trans_eq (by ring))
  obtain ⟨u,hu,ht⟩ := hg.tail
  have hD : ‖(T-U) G‖ ≤ (‖T‖+‖U‖)*(E/a.S) := by
    have hu' : (T-U) (u:H) = 0 := by
      rw [ContinuousLinearMap.sub_apply,hT u hu,sub_self]
    rw [←show (T-U) (G-(u:H)) = (T-U) G by rw [map_sub,hu',sub_zero]]
    exact ((T-U).le_opNorm _).trans (mul_le_mul (norm_sub_le _ _) ht
      (norm_nonneg _) (by positivity))
  have hM : ‖T G-U G'‖ ≤ (‖T‖+‖U‖)*(E/a.S)+‖U‖*(E/a.S) := by
    rw [show T G-U G' = (T-U) G + U (G-G') by
      rw [ContinuousLinearMap.sub_apply,map_sub,sub_add_sub_cancel]]
    exact (norm_add_le _ _).trans (add_le_add hD
      ((U.le_opNorm _).trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))))
  have hU : ‖⟪F,T G⟫_ℂ-⟪F',U G'⟫_ℂ‖ ≤ 2*(P/a.S)*(E/a.S)*(‖T‖+‖U‖) := by
    rw [show ⟪F,T G⟫_ℂ-⟪F',U G'⟫_ℂ =
      ⟪F-F',T G⟫_ℂ + ⟪F',T G-U G'⟫_ℂ by rw [inner_sub_left,inner_sub_right,sub_add_sub_cancel]]
    exact (norm_add_le _ _).trans ((add_le_add
      ((norm_inner_le_norm _ _).trans (mul_le_mul h₁
        ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hg.main (norm_nonneg _)))
        (norm_nonneg _) (by positivity)))
      ((norm_inner_le_norm _ _).trans (mul_le_mul hf'.main hM (norm_nonneg _)
        (by positivity)))).trans_eq (by ring))
  change ‖⟪F,kineticJet v (lift a z g) + T G⟫_ℂ -
    ⟪F',kineticJet v (lift a z' g) + U G'⟫_ℂ‖ ≤ _
  rw [inner_add_right,inner_add_right,add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add hK hU)

end Critical.Shield.Method.Vary.Gauge.Shot
