import Critical.TransitSparseWindows
import Critical.TransitSparseBoardTrim

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseTripleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def IndexedChannels (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) : Prop :=
  ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} {y : ℝ}
    (h : s.Room w) (_p : s.Shot y), Spatial.Small (2*Real.exp y) →
    Spatial.Channel h.indexed W (s.grid.firstFace y) (Real.exp y) A h.cube

theorem delayed_settled (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (hc : Clipping W φ 64 B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hδ : q.δ ≤ 4*β) (hu : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hi : IndexedChannels W φ m B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop, Settled W φ m B J R A := by
  have ht : Tendsto (fun r : ℝ => 2*(2*r)) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).const_mul_atTop (by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually
    (delayed_scarcity W φ m hB d hc hT hh hδ hu hg)] with R hR hr
  filter_upwards [eventually_gt_atTop (0:ℝ),hr] with J hJ hj
  exact trim hJ hR (padded_of_scarcity hj (by linarith only [hu]) hi)

theorem triple_from_channels (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (hc : Clipping W φ 64 B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hg₁ : ∀ᶠ M in atTop, Nonempty (Gauge W φ m.half B M))
    (hg₂ : ∀ᶠ M in atTop, Nonempty (Gauge W φ m.half.half B M))
    (hi : IndexedChannels W φ m B) (hi₁ : IndexedChannels W φ m.half B)
    (hi₂ : IndexedChannels W φ m.half.half B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop, Board.Triple W φ m B J R A := by
  have h₁ : q.half.δ ≤ 4*(β/2) := by
    change q.δ ≤ 4*(β/2)
    linarith only [hδ,q.beta]
  have h₂ : q.half.half.δ ≤ 4*(β/2/2) := by
    change q.δ ≤ 4*(β/2/2)
    linarith only [hδ]
  filter_upwards [delayed_settled W φ m hB d hc hT hh (by linarith only [hδ,q.beta]) hu hg hi,
    delayed_settled W φ m.half hB d.half hc hT hh h₁ (by linarith only [hu,q.beta]) hg₁ hi₁,
    delayed_settled W φ m.half.half hB d.half.half hc hT hh h₂
      (by linarith only [hu,q.beta]) hg₂ hi₂] with R hr hr₁ hr₂
  filter_upwards [hr,hr₁,hr₂] with J hj hj₁ hj₂
  filter_upwards [hj,hj₁,hj₂] with A ha ha₁ ha₂
  exact ⟨ha,ha₁,ha₂⟩

end Gauge
end Critical.Shield.Method.Vary
