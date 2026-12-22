import PaperAlignment.ShapeChordWaveTail
import PaperAlignment.ShapeChordWaveChecks

/-! Uniform integrated price of the differentiated wave on the good
set, with the full Gaussian contraction subtracted. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance chordUniformWavesOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Shot Outer

open TwoLoop.Return.FinitePart
theorem segment_wave_averaged (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (η ρ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N in atTop, ∀ {u : Icc (0:ℝ) 1} {A θ : ℝ} {s : Gauge W (segment η ρ u.val u.property) m B A} {w : Input}
    (h : s.Room w), w ∈ Plate β J A → Fit N A θ →
    ∀ {j : ℕ} (hj : j < s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
    h.Activation j (Real.exp (-b*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-A) →
    let a := h.contact hj.le hy
    a.S = Tangent.Radii.radius N A θ 0 ^ 2 → ∀ k, squareSum (periodicFrequency 1 k) ≤ 128 →
    Paid (ν₁) (shortDelta k (h.safe j) (bornWave a (segment η ρ u.val u.property) (Seed.copy W 0) h.data.i h.data.g)
      (liftOp a) (freeNoise ψ (Seed.copy W 0) h.data.i h.data.g))
      ((root N)^(-105:ℤ)) := by
  let φ₀ := segment η ρ 0 ⟨le_rfl,zero_le_one⟩
  obtain ⟨D,hD,ht⟩ := all_jet_tail W ψ m B J
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp (segment_checks W η ρ m B hb)
  filter_upwards [ht,eventually_ge_atTop N₀,short_exp (b:=4) (by norm_num),
    short_exp zero_lt_one,grows.eventually (eventually_ge_atTop D),
    grows.eventually (eventually_ge_atTop (1600:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1 ^ 2)),
    grows.eventually (eventually_ge_atTop (2*|J|)),
    grows.eventually (eventually_ge_atTop (liftFactor q B)),
    grows.eventually (eventually_ge_atTop (waveFactor φ₀)),
    grows.eventually (eventually_ge_atTop (doubleFactor φ₀)),
    grows.eventually (eventually_ge_atTop (Real.sqrt (noiseCost ψ))),
    grows.eventually (eventually_ge_atTop (Real.sqrt (energyPrice ψ))),
    eventually_ge_atTop (2*(φ₀.radius+3)),eventually_ge_atTop (2*(ψ.radius+3))]
    with N hR hN h₄ h₁ hd hx hx' hJ hp hv hv' hψ hψ' hφ hψ₀
  intro u A θ s w h hw p j hj y hy ha hs a he k hk
  let φ := segment η ρ u.val u.property
  obtain ⟨hl,hu,hp',hu',hg,hm⟩ := h.plate_physical hw p hx hx' hJ hp he
  obtain ⟨hq,hq',-⟩ := h.plate_strength hw p
  have hc := (h₀ A (hN.trans p.low) (u:=u) h hw.1 hq hq' hj.le hy ha hl hu).2
  have hd' : Scale (root N) 1 D := Scale.fixed (by linarith only [hx]) hD.le hd
  have ht := a.positive
  have hσ := h₁ p.low
  rw [neg_mul,one_mul] at hσ
  have hz := field_size ht hx hd' hp' hu' hg hm hv hv' hψ hψ' (h₄ p.low)
    (hσ.shrink measureReal_nonneg hs)
  have heps := h.data.i.positive
  have hi := Charge.point_clear φ (hφ.trans (p.low.trans hw.1)) h.data
  have hi' := Charge.point_clear ψ (hψ₀.trans (p.low.trans hw.1)) h.data
  have hr := tail_excess ψ (Seed.copy W 0) hg.nn (hR h hw p)
  have hf := hp'.nn
  refine Paid.raise ?_ hz.le
  refine jet_paid a h.cube rfl (by linarith only [hi,heps]) (by linarith only [hi',heps])
    hk hc rfl le_rfl (by positivity) (h.green_shifts hj hy) ?_ (by positivity)
    hr (h.safe_meas hj.le)
  intro z
  exact (norm_mul_le _ _).trans (mul_le_mul (h.green_shifts hj hy k hk z).zero
    (h.bare_smooth hj hy k hk z).zero (norm_nonneg _) (by positivity))

end Room
end Gauge
end Critical.Shield.Method.Vary
