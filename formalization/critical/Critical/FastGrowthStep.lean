import Critical.FastGrowthCharge

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance fastGrowthStepOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
local notation "I" => Grid 4
variable {s t x y A B : ℝ} {a L : Coordinates.Kinetic}

open Compare
namespace Growth
variable {K q b v d e h R g y' z : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {σ H M J E U V : ℝ} {S T : Modes.Sample Ω} {P Q : Ω → UnitTorusOperator}

def debit (E U V : ℝ) := E + (6*U*V+3*V^2)

def action (μ : Measure Ω) (S : Modes.Sample Ω) (s x y : ℝ) (a L : Coordinates.Kinetic)
    (P : Ω → UnitTorusOperator) (σ A E : ℝ) :=
  E + Near.price A (primary μ S s a) (velocity μ S s a L P σ) x y a L

theorem scalar_step {v' v₁ p r C : ℝ}
    (hu : v₁ = v + p) (hd : |p-r| ≤ E+C) (hj : |v'-v₁| ≤ U)
    (hc : C + |r| ≤ (q+|v|)*g) : q+|v'| ≤ (q+|v|)*(1+g)+(E+U) := by
  have hh : |v'| ≤ |v| + |r| + |p-r| + |v'-v₁| := by
    conv_lhs => rw [show v'=v+r+(p-r)+(v'-v₁) by rw [hu]; ring]
    exact (abs_add_le _ _).trans (add_le_add_right
      ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)) _)
  linarith only [hh,hd,hj,hc]

theorem advance_step (h : Secure S s a H) (g' : Secure S t a M) (f : Secure T t a J)
    (hp : Mark P) (hq : Mark Q) (hA : Near A)
    (hc : Clip K q (primary μ S s a) (leading a) (leadingMark a L) x y R a L)
    (hh : Contractions μ S s t a L P σ (y-x) (action μ S s x y a L P σ A E))
    (hi : Insertion μ S T t a L (changeScreen S s t a P) Q σ U V) :
    q+|velocity μ T t a L Q σ| ≤ (q+|velocity μ S s a L P σ|)*(1+rise A K*q*(y-x)) +
      debit E U V := by
  have hj := hi.cost g' f (h.transport_mark g' hp) hq
  unfold Contractions action at hh
  dsimp only at hh
  exact scalar_step (h.velocity_step g' L hp σ)
    (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hh)
    (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hj)
    (hc.increase hA _)

omit [IsProbabilityMeasure μ] in
theorem local_bill (hA : Near A)
    (hc : Clip K q (primary μ S s a) (leading a) (leadingMark a L) x y R a L)
    (hv : q+|velocity μ S s a L P σ| ≤ B) :
    bill μ S s a L P σ (y-x) (action μ S s x y a L P σ A E) U V ≤
      debit E U V + rest A K*q*B*R*(y-x) := by
  have hh := rest_nonneg hA (zero_le_one.trans hc.large)
  have he := hc.budget hA (velocity μ S s a L P σ)
  have hd := he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (mul_nonneg hh hc.pos.le))
      (hc.pos.le.trans hc.small)) hc.time)
  unfold bill action debit
  linarith only [hd]

end Growth
end Critical.LinearFlow.Meter.Trace
