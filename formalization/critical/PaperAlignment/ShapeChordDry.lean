import PaperAlignment.ShapeChordRaw

/-! Local removal of the clamp with the scale fixed and the profile
varying. A sequence of different profiles can have different gauges. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 840000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ ρ : UnitTorusMollifier}
  {β N K B J A : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open MeanPath Critical.Shape Outer.Start TwoLoop.Return.FinitePart
variable {w v : Input} {s : Gauge W ρ m B A} {z : ℕ → Ω}

theorem raw_sample (h : s.Room w) (z : ℕ → Ω) :
    h.raw z = w.2.1.2.1 • ρ.sample (Seed.copy W 0) h.data.i.ε z := by
  have he : retain (h.noise z) = h.noise z := by
    refine ContinuousMap.ext fun x => ?_
    rw [retain_apply,noise]
    exact Complex.ext rfl (by rw [Complex.ofReal_im,ρ.sample_real])
  rw [raw,he]
  rfl

theorem shape_dry (h : s.Room w) (hz : h.Dry z)
    {r : ℕ → UnitTorusMollifier} {u : ℕ → Input}
    {b : ∀ l, Gauge W (r l) m B A} (hb : ∀ l, (b l).Room (u l))
    (he : ∀ l, (hb l).data.i.ε = h.data.i.ε)
    (hu : Tendsto u atTop (𝓝 w))
    (hr : Tendsto (fun l => (r l).sample (Seed.copy W 0) h.data.i.ε z) atTop
      (𝓝 (ρ.sample (Seed.copy W 0) h.data.i.ε z))) :
    ∀ᶠ l in atTop, bare (u l).2.1.1 ((u l).2.1.2.1 •
      (r l).sample (Seed.copy W 0) h.data.i.ε z) = (b l).potentialAt 0 (u l) z := by
  have ht := hu.snd_nhds.fst_nhds.snd_nhds.fst_nhds.smul hr
  rw [Dry,raw_sample] at hz
  filter_upwards [ht.norm.eventually_lt tendsto_const_nhds hz] with l hl
  have hd : (hb l).Dry z := by rw [Dry,raw_sample,he]; exact hl
  rw [(hb l).dry_value hd,raw_sample,he]

end Critical.Shield.Method.Vary.Gauge.Room
end