import Critical.TangentFourthPlan

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fourthSignalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P
open Outer Charge

open Shot

theorem fourth_signal (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w), w ∈ Plate β J A → Fit N A θ →
    ∀ {j : ℕ} (hj : j < s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
    h.Activation j (Real.exp (-b*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-A) →
    let a := h.contact hj.le hy
    a.S = Tangent.Radii.radius N A θ 0 ^ 2 →
    Outer.Block.Fourth (ν₁) Set.univ (Real.sqrt a.S) ((root N)^(-127:ℤ)/a.S)
      (Outer.Block.short (h.safe j) (freeNoise ψ (Seed.copy W 0) h.data.i h.data.g)
        (liftOp a) (Outer.Block.direct φ (Seed.copy W 0) h.data.i a h.data.g)) := by
  obtain ⟨D,hD,ht⟩ := jet_tail W φ ψ m B J
  filter_upwards [ht,short_exp zero_lt_one,grows.eventually (eventually_ge_atTop D),
    grows.eventually (eventually_ge_atTop (Real.sqrt (noiseCost ψ))),
    grows.eventually (eventually_ge_atTop (Real.sqrt (energyPrice ψ))),
    eventually_ge_atTop (2*(ψ.radius+3)),eventually_ge_atTop (2:ℝ),
    fourth_ready W φ m B J hb] with N hR h₁ hd hψ hψ' hψ₀ hn h₀
  intro A θ s w h hw p j hj y hy ha hs a he
  obtain ⟨u⟩ := h₀ h hw p hj hy ha he Set.univ
  have ht := a.positive
  have hσ := h₁ p.low
  rw [neg_mul,one_mul] at hσ
  have hl : h.data.i.ε^2 ≤ a.S := by
    have hu := (p.stretch_range (Plate.limits hw s.pos.le).1
      (Plate.limits hw s.pos.le).2).1
    change root N / 2 ≤ Tangent.Radii.radius N A θ 0 / Real.exp (-(-w.1)) at hu
    rw [neg_neg] at hu
    have hh := (one_le_div (Real.exp_pos _)).mp (le_trans
      (show 1 ≤ root N/2 by linarith only [u.large]) hu)
    rw [he,data,record_scale,neg_neg]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hh 2
  have hh : Real.exp (-4*A)/a.S ≤ Real.exp (-A) := by
    rw [div_le_iff₀ ht]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le)
    rw [data,record_scale,neg_neg,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
    norm_num
    linarith only [(Plate.limits hw s.pos.le).2,hn,p.low]
  have hi := Charge.point_clear ψ (hψ₀.trans (p.low.trans hw.1)) h.data
  have hd' : Scale (root N) 1 D := Scale.fixed u.strength.big hD.le hd
  have hr := tail_excess ψ (Seed.copy W 0) h.data.g_positive.le (hR h hw p)
  have heps := h.data.i.positive
  have hu := u.signal h.cube (by linarith only [hi,heps] : h.data.i.ε*ψ.radius < 1 / 2)
    hd' hψ hψ' hr (by rw [Real.sq_sqrt ht.le];exact hσ.shrink (by positivity) hh)
    (h.safe_meas hj.le) (hσ.shrink measureReal_nonneg hs)
  rwa [Real.sq_sqrt ht.le] at hu

end Room
end Gauge
end Critical.Shield.Method.Vary

