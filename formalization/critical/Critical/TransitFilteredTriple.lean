import Critical.TransitSparseTriple
import Critical.TransitSparseIndexed

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredTripleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
open Spatial Shot.Sparse Alarm.OffBall
variable [StandardBorelSpace Ω]

structure PaddedTriple (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ) : Prop where
  main : Padded W φ m B J (2*(2*R))
  first : Padded W φ m.half B J (2*(2*R))
  second : Padded W φ m.half.half B J (2*(2*R))
  middle : ∀ᶠ A in atTop, Nonempty (Gauge W φ m.half B A)

theorem delayed_padded (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (hc : Clipping W φ 64 B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hδ : q.δ ≤ 4*β) (hu : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hi : IndexedChannels W φ m B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, Padded W φ m B J (2*(2*R)) := by
  have ht : Tendsto (fun r : ℝ => 2*(2*r)) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).const_mul_atTop (by norm_num)
  filter_upwards [ht.eventually
    (delayed_scarcity W φ m hB d hc hT hh hδ hu hg)] with R hr
  filter_upwards [hr] with J hj
  exact padded_of_scarcity hj (by linarith only [hu]) hi

theorem padded_triple (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (hc : Clipping W φ 64 B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hg₁ : ∀ᶠ M in atTop, Nonempty (Gauge W φ m.half B M))
    (hg₂ : ∀ᶠ M in atTop, Nonempty (Gauge W φ m.half.half B M))
    :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, PaddedTriple W φ m B J R := by
  have hi {β : ℝ} {a : Plan β} (r : Method a.setup) : IndexedChannels W φ r B := by
    intro A s w y h p hs
    exact h.indexed_channel p hs
  have h₁ : q.half.δ ≤ 4*(β/2) := by
    change q.δ ≤ 4*(β/2)
    linarith only [hδ,q.beta]
  have h₂ : q.half.half.δ ≤ 4*(β/2/2) := by
    change q.δ ≤ 4*(β/2/2)
    linarith only [hδ]
  filter_upwards [delayed_padded W φ m hB d hc hT hh (by linarith only [hδ,q.beta]) hu hg (hi _),
    delayed_padded W φ m.half hB d.half hc hT hh h₁ (by linarith only [hu,q.beta]) hg₁ (hi _),
    delayed_padded W φ m.half.half hB d.half.half hc hT hh h₂
      (by linarith only [hu,q.beta]) hg₂ (hi _)] with R hr hr₁ hr₂
  filter_upwards [hr,hr₁,hr₂] with J hj hj₁ hj₂
  exact ⟨hj,hj₁,hj₂,hg₁⟩

end Gauge
end Critical.Shield.Method.Vary
