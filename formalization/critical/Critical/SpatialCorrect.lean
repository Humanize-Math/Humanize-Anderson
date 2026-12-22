import Critical.SpatialRaw

/-! All factors that are small only by inverse powers of the cutoff
enter the uniform error. Their coefficients are independent of
the threshold used to select exceptional scales. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}

def priceFactor (o : Optic Z β) (q : Plan β) (ξ : ℝ) :=
  cellFee o q * transfer o ξ

def spillFactor (o : Optic Z β) (q : Plan β) (ξ : ℝ) :=
  (priceFactor o q ξ * (2/β)*2 + 6*o.C/β*(2*transfer o ξ))

def baseFactor (o : Optic Z β) (A : ℝ) := 6*o.C/β*o.E*A

theorem price_nn (o : Optic Z β) (q : Plan β) (ξ : ℝ) :
    0 ≤ priceFactor o q ξ := mul_nonneg (cellFee_nn o q) (transfer_nn o q.beta ξ)

theorem spill_nn (o : Optic Z β) (q : Plan β) (ξ : ℝ) :
    0 ≤ spillFactor o q ξ := by
  have := price_nn o q ξ
  have := transfer_nn o q.beta ξ
  have := q.beta
  have := o.hc
  unfold spillFactor
  positivity

theorem base_nn (o : Optic Z β) (hβ : 0 < β) (hA : 0 ≤ A) : 0 ≤ baseFactor o A := by
  have := o.hc
  have := o.hE
  unfold baseFactor
  positivity

theorem step_algebra (o : Optic Z β) (q : Plan β)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hT : 0 ≤ T)
    (h : K ≤ transfer o ξ*(v+loss q n*(2*T))) :
    cellFee o q*d*K + 6*o.C/β*leak q n*(2*transfer o ξ*T) +
        6*o.C/β*o.E*A*(s^2/w^2) ≤
      priceFactor o q ξ*d*v + spillFactor o q ξ*leak q n*T + baseFactor o A*(s^2/w^2) := by
  have hp := price_nn o q ξ
  have hl := loss_nn q n
  have he := mul_le_of_le_one_left
    (by positivity : 0 ≤ priceFactor o q ξ*loss q n*(2*T)) hd'
  have ht := mul_le_mul_of_nonneg_left h (mul_nonneg (cellFee_nn o q) hd)
  unfold spillFactor baseFactor priceFactor loss at *
  linarith only [he,ht]

theorem corrected_step {U : UnitTorus → ℝ} (h : Channel a W₀ j w M hG)
    (hs : Small s) (ht : a.τ ≤ s^2) (hu : s^2 ≤ w^2) (hf : 0 < t) (he : s^2 = 3*t)
    (hl : s ≤ r) (hr : r^2 ≤ 3*s^2)
    (hd : 0 < d) (hd' : d ≤ 1) (hq : Discount o a W₀ j s d z x)
    (top : Top (a.pre j) z u w ξ A) (hi : 0 ≤ ξ) (hA : 0 ≤ A)
    (hδ : loss q (ticks a) ≤ 1/2)
    (img : Image a o u w r A U) (hT : 0 ≤ T) (hU : ∀ x, U x ≤ T) :
    ‖value hG hf u x - value hG (by positivity : 0 < 4*t) u x‖ ≤
      priceFactor o q ξ*d*U x + spillFactor o q ξ*leak q (ticks a)*T +
        baseFactor o A*(s^2/w^2) := by
  obtain ⟨h₁,h₂⟩ := regain h top hi hA hδ img hU
  have hn := transfer_nn o q.beta ξ
  have h₃ (y) : W y s o.κ u ≤ s^2*(2*transfer o ξ*T) := by
    rw [show 2*transfer o ξ*T = transfer o ξ*(2*T) by ring]
    exact shifted_value o q.beta hs img.small hl hr (by positivity)
      (by linarith only [o.half,o.hk]) ((h₁ y).trans_eq (by ring))
  have h₄ : W x s o.η u/s^2 ≤ transfer o ξ*(U x+loss q (ticks a)*(2*T)) := by
    have := (by positivity : 0 ≤ r^2*(A/w^2)).trans (img.rhs x)
    have := loss_nn q (ticks a)
    exact (div_le_iff₀' (sq_pos_of_pos hs.pos)).mpr
      (shifted_value o q.beta hs img.small hl hr (by positivity)
        le_rfl ((h₂ x).trans_eq (by ring)))
  exact (raw_step h hs ht hu hf he hd hd' hq top hA
    (by positivity) h₃).trans (step_algebra o q hd.le hd' hT h₄)

end Critical.Shield.Spatial
