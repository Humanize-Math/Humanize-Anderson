import Critical.TangentFourthRate

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Block
open PAM4D FixedMass MeasureTheory Modes Filter Topology Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBlockPayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "ν" => (volume : Measure UnitTorus)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open TwoLoop.Return.Difference.Fourth (cost cost_nonneg cost_neg tariff tariff_nonneg)
open Shield.Alarm Shield.Alarm.Mass
variable {w κ δ A B R C : ℝ} {M N : Op} {x y : UnitTorus} {u v : H}

open Start (Major)

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {E : Set Ω} {n p : ℕ} {X Y : Ω → Op}
local notation "μ" => (P : Measure Ω)
local notation "e" => torusOperatorMode 1

open Shield.Method.Vary.Gauge.Shot (Scale jetCost liftOp Paid excess)
variable {φ ψ : UnitTorusMollifier} {i : Cutoff} {a : Contact Ω δ}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {g c d t : ℝ} {S : Set Ω}

structure Motion (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (i : Cutoff)
    (a : Contact Ω δ) (E : Set Ω) (g c w t : ℝ) where
  A : ℝ
  B : ℝ
  L : ℝ
  d : ℝ
  positive : 0 < w
  radius : a.S = w^2
  large : 256 ≤ t
  start : Scale t 3 (w^2/i.ε^2)
  strength : Scale t (-49) g
  small : 0 < g
  α : Scale t 1 A
  β : 0 ≤ B
  δ' : 0 ≤ d
  bulk : Scale t 1 (liftFactor φ A B d + A)
  pay : Charges φ W i a E g c w A (amplitudeSq i a.S g)
  bound : ∀ z, ‖liftOp a z‖ ≤ L
  growth : Scale t 4 L
  mass : |c-1| ≤ d*amplitudeSq i a.S g/a.S
  inverse : Steady P E 4 w (B*a.S) a.G

namespace Motion
variable (h : Motion φ W i a E g c w t)

theorem factor : Scale t 1 (liftFactor φ h.A h.B h.d) := by
  refine h.bulk.shrink ?_ (le_add_of_nonneg_right h.α.nn)
  have ha := h.α.nn
  have hb := h.β
  have hd := h.δ'
  unfold liftFactor
  positivity

include h in
theorem amplitude : 0 < amplitudeSq i a.S g ∧ Scale t (-92) (amplitudeSq i a.S g) := by
  have hg := h.small
  have hs := a.positive
  have he := i.positive
  constructor
  · unfold amplitudeSq; positivity
  · rw [h.radius]
    exact h.start.amplitude h.strength

include h in
theorem lift : Rows P E 2 4 w (t^(-45:ℤ)) (liftOp a) := by
  have hw := h.positive.le
  obtain ⟨ht,hh⟩ := h.amplitude
  exact (h.pay.lift hw ht h.α.nn h.β h.δ' h.mass h.inverse).increase hw
    (h.bulk.mul (hh.root (by decide : (-92:ℤ) ≤ -46 + -46))).le

include h in
theorem error : Rows P E 2 4 w (t^(-91:ℤ))
    (fun z => liftOp a z - direct φ W i a g z) := by
  have hw := h.positive.le
  obtain ⟨ht,hh⟩ := h.amplitude
  exact (h.pay.remainder hw ht h.α.nn h.β h.δ' h.mass h.inverse).increase hw
    (h.factor.mul hh).le

include h in
theorem signal {Q : KineticMatrix} (hQ : matrixCube Q (1/8))
    (hi : i.ε * ψ.radius < 1 / 2)
    (hD : Scale t 1 d) (hψ : Real.sqrt (noiseCost ψ) ≤ t)
    (hψ' : Real.sqrt (energyPrice ψ) ≤ t)
    (he : Paid P (excess (d/i.ε^2) (freeNoise ψ W i g)) R)
    (hr : Scale t (-200) (R/w^2)) (hS : MeasurableSet S)
    (hh : Scale t (-200) ((μ).real Sᶜ)) :
    Fourth P E w (t^(-127:ℤ)/w^2)
      (short S (freeNoise ψ W i g) (liftOp a) (direct φ W i a g)) := by
  have hσ := h.positive
  have hu := h.pay.noise hσ h.amplitude.1 h.α.nn h.β h.δ' h.mass h.inverse h.bound ψ hi
    hQ (div_nonneg hD.nn (sq_nonneg _)) he hS rfl
  refine hu.increase hσ.le ((le_div_iff₀' (by positivity)).mpr ?_)
  rw [h.radius]
  exact (short_bound hσ h.large h.α h.bulk h.factor.nn hD h.start h.strength
    hψ hψ' h.growth hr hh).le

end Motion


end Critical.Trajectory.FirstContact.Outer.Block

