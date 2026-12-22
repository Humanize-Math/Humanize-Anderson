import PaperAlignment.ResolvedDirection

/-! Solve both initial rows and the twelve terminal equations before
choosing the damped test.  The last bound keeps the full decay rate
of the schedule and absorbs rounding at the starting radius. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open Method.Vary Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
local notation "Column" => Velocity MatrixData
variable {n θ C g d : ℝ} {T : Readings MatrixData}
local notation "r" => Tangent.Radii.radius n n θ
local notation "J" => Tangent.Radii.count n n θ

def velocity (n θ : ℝ) (X : Column) : State :=
  (X.2.1 / Tangent.Radii.radius n n θ 0 ^ 2,X.2.2.1,X.2.2.2)

private theorem final_decay (p : Fit n n θ) (hu : g ≤ 1) :
    g*n^(-1/50:ℝ) * (r 0 / r J)^(1/4:ℝ) ≤ Real.exp (-(1-1/100)/4*n) := by
  have hn := zero_lt_one.trans p.positive
  have hr := p.pos (Nat.zero_le _)
  have ha := (p.brackets (Nat.zero_le _)).2
  rw [p.time_zero] at ha
  have he : r J = Real.exp (-n/100) := by
    rw [Tangent.Radii.radius,if_neg (lt_irrefl _)]
  rw [he]
  refine (mul_le_mul (mul_le_of_le_one_left (by positivity) hu)
    (Real.rpow_le_rpow (div_pos (p.pos (Nat.zero_le _)) (Real.exp_pos _)).le
      (div_le_div_of_nonneg_right ha (Real.exp_pos _).le) (by norm_num : (0:ℝ) ≤ 1/4))
    (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_sub,← Real.exp_mul,Real.rpow_def_of_pos hn,← Real.exp_add,Real.exp_le_exp]
  linarith only [Real.log_nonneg p.positive.le]

structure Chain (T : Readings MatrixData) (C d n θ g : ℝ) : Prop where
  regime : Regime C n θ
  schedule : Fit n n θ
  pos : 0 < g
  coupling : g^2*n ≤ 64
  small : C*n^(-1/50:ℝ) ≤ 1
  estimates : Estimates (T.m 0) (T.b 0) C d n g
  start : ∀ a b, Matched (T.m 0) (T.b 0) C d n g a b →
    T.Initial ((regime.geometry schedule pos coupling).budget regime.ready)
      (regime.geometry schedule pos coupling).size a b
  loop : ∀ a b, Matched (T.m 0) (T.b 0) C d n g a b →
    T.Iteration ((regime.geometry schedule pos coupling).budget regime.ready)
      (regime.geometry schedule pos coupling).size a b

structure Ends (T : Readings MatrixData) (C d n θ g : ℝ) (X : Column) : Prop where
  speed : X.1 = 1
  system : T.matrix (Tangent.Radii.count n n θ) X = 0
  scalar : |(velocity n θ X).1| * Tangent.Radii.radius n n θ 0 ^ 2 ≤ 2*n
  noise : |(velocity n θ X).2.1 + d*(g^2)^2| ≤ Tangent.cost C*(g^2)^2*n^(-1/200:ℝ)
  matrix : ‖(velocity n θ X).2.2‖ ≤ 184*(1+C)*g^2*n^(-1/200:ℝ)
  segments : ∀ i ≤ Tangent.Radii.count n n θ, T.D i X ≤ 4*(1+C)*(g*n^(-1/50:ℝ))*
    (Tangent.Radii.radius n n θ 0 / Tangent.Radii.radius n n θ i)^(1/4:ℝ)
  final : T.D (Tangent.Radii.count n n θ) X ≤ 4*(1+C) * Real.exp (-(1-1/100)/4*n)

theorem Chain.resolve (h : Chain T C d n θ g) : ∃ X, Ends T C d n θ g X := by
  have hn := h.regime.ready.large
  have hc := h.regime.ready.constant
  obtain ⟨a,b,hf,_⟩ := h.estimates.solve (zero_le_one.trans hn) h.pos h.small
  let z := Shooting.resolved h.regime h.schedule h.pos h.coupling h.estimates.lead
    hf (h.start a b hf) (h.loop a b hf)
  obtain ⟨ρ,⟨he,_,_,_,hv,hG,_,hd⟩,_⟩ := z.T_decay
  let X : Column := Tangent.Match.trial a b g (1,ρ)
  have heq : velocity n θ X = z.forward ρ := by
    change ((1*a+ρ.1) / r 0 ^ 2,1*b+g*ρ.2.1,ρ.2.2) =
      (a / r 0 ^ 2 + ρ.1 / r 0 ^ 2,b+g*ρ.2.1,ρ.2.2)
    rw [one_mul,one_mul,add_div]
  refine ⟨X,rfl,he,?_,?_,?_,hd,?_⟩
  · rw [heq]
    exact Shooting.resolved_scalar h.regime h.schedule h.pos h.coupling h.estimates.lead
      hf (h.start a b hf) (h.loop a b hf) ρ he
  · rw [heq]; exact hv
  · rw [heq]; exact hG
  refine (hd J le_rfl).trans ?_
  change 4*(1+C)*(g*n^(-1/50:ℝ)) * (r 0/r J)^(1/4:ℝ) ≤ _
  rw [mul_assoc]
  have hu := (h.regime.weak h.pos h.coupling).trans
    (Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num))
  exact mul_le_mul_of_nonneg_left (final_decay h.schedule hu) (by positivity)

#print axioms Chain.resolve
end Critical.Shield.Prescribed
