import PaperAlignment.ShapeFourthReady
import PaperAlignment.ShapeFourthTail
import PaperAlignment.ShapeChordWaveTail

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance segmentFourthSignalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def SignalCost (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B J N : ℝ) (χ : UnitTorusMollifier) : Prop :=
  Real.sqrt (noiseCost χ) ≤ root N ∧ Real.sqrt (energyPrice χ) ≤ root N ∧ 2*(χ.radius+3) ≤ N ∧
  ∃ D : ℝ, 0 < D ∧ D ≤ root N ∧
    ∀ {φ : UnitTorusMollifier} {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w), w ∈ Plate β J A → Fit N A θ →
    Paid (ν₁) (tailField χ (Seed.copy W 0) h.data.i h.data.g D) (Real.exp (-4*A))

theorem signal_cost (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (χ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) :
    ∀ᶠ N in atTop, SignalCost W m B J N χ := by
  obtain ⟨D,hD,ht⟩ := all_jet_tail W χ m B J
  filter_upwards [ht,grows.eventually (eventually_ge_atTop D),
    grows.eventually (eventually_ge_atTop (Real.sqrt (noiseCost χ))),
    grows.eventually (eventually_ge_atTop (Real.sqrt (energyPrice χ))),
    eventually_ge_atTop (2*(χ.radius+3))] with N hR hd hψ hψ' hψ₀
  exact ⟨hψ,hψ',hψ₀,D,hD,hd,hR⟩

theorem segment_fourth_signal (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1) {χ : UnitTorusMollifier},
    χ = φ ∨ χ = ψ ∨ χ = (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) →
    ∀ {A θ : ℝ} {s : Gauge W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input}
    (h : s.Room w), w ∈ Plate β J A → Fit N A θ →
    ∀ {j : ℕ} (hj : j < s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
    h.Activation j (Real.exp (-b*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-A) →
    let a := h.contact hj.le hy
    a.S = Tangent.Radii.radius N A θ 0 ^ 2 →
    Outer.Block.Fourth (ν₁) Set.univ (Real.sqrt a.S) ((root N)^(-127:ℤ)/a.S)
      (Outer.Block.short (h.safe j) (freeNoise χ (Seed.copy W 0) h.data.i h.data.g)
        (liftOp a) (Outer.Block.direct (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) (Seed.copy W 0) h.data.i a h.data.g)) := by
  obtain ⟨D,hD,ht⟩ := segment_jet_tail W φ ψ m B J
  let ξ := (Critical.TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩)
  filter_upwards [ht,short_exp zero_lt_one,grows.eventually (eventually_ge_atTop D),
    grows.eventually (eventually_ge_atTop (Real.sqrt (noiseCost ξ))),
    grows.eventually (eventually_ge_atTop (Real.sqrt (energyPrice ξ))),
    eventually_ge_atTop (2*(ξ.radius+3)),eventually_ge_atTop (2:ℝ),
    segment_fourth_ready W φ ψ m B J hb,signal_cost W φ m B J,signal_cost W ψ m B J]
    with N hr h₁ hd₀ hξ hξ' hξ₀ hn h₀ hf hg
  intro tₛ htₛ χ hχ A θ s w h hw p j hj y hy ha hs a he
  have hh₀ : SignalCost W m B J N χ := by
    rcases hχ with rfl' | rfl' | rfl' <;> subst χ
    · exact hf
    · exact hg
    · exact ⟨hξ,hξ',hξ₀,D,hD,hd₀,hr htₛ⟩
  obtain ⟨hψ,hψ',hψ₀,D,hD,hd,hR⟩ := hh₀
  obtain ⟨u⟩ := h₀ htₛ h hw p hj hy ha he Set.univ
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
  have hi := Charge.point_clear χ (hψ₀.trans (p.low.trans hw.1)) h.data
  have hd' : Scale (root N) 1 D := Scale.fixed u.strength.big hD.le hd
  have hr := tail_excess χ (Seed.copy W 0) h.data.g_positive.le (hR h hw p)
  have heps := h.data.i.positive
  have hu := u.signal h.cube (by linarith only [hi,heps] : h.data.i.ε*χ.radius < 1 / 2)
    hd' hψ hψ' hr (by rw [Real.sq_sqrt ht.le];exact hσ.shrink (by positivity) hh)
    (h.safe_meas hj.le) (hσ.shrink measureReal_nonneg hs)
  rwa [Real.sq_sqrt ht.le] at hu

end Room
end Gauge
end Critical.Shield.Method.Vary
