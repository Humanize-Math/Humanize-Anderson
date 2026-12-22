import Critical.RadialPair
import Critical.MeanClosed
import Critical.JointPointPrefix
import Critical.AlarmPriorPeel
import Critical.JointHighLong
import Critical.JointCellSmall

/-! The short-threshold and marked estimates are consequences of the
prefix induction. Only the positive limiting thresholds on a sequence
of increasingly many prior changes enter this reduction. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance radialTailFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}


local notation "μ₀" => (law P : Measure (Space Ω))


namespace MeanPath

variable {i j : ℕ} {x y A g : ℝ}



def PositiveLimit (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (r : Contact.Rates) : Prop :=
  ∀ c > 0, ∃ e : TailRange, e.z ≤ 1 ∧ e.c ≤ c ∧ PointCut.LongStep W φ m L B J r e

theorem uniform_tail (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L : ℝ) (hl : 0 ≤ L+1)
    (b : Family m) (hb : 0 < B) (hT : TalentiSharpSobolev4) :
    ∀ᶠ l in atTop, ∀ J : ℝ, PositiveLimit W φ m L B J (rateAt l) →
      ∃ e : TailRange, PeelControl W φ q m L B J (rateAt l) e ∧
        ∀ K : ℝ, 1 < (β/6)^(1/4:ℝ)*K → PrefixMode W φ q m L B J K (rateAt l) := by
  obtain ⟨D,_,h⟩ := uniform_pair_step W φ m L b.profiles b.moving hb
  filter_upwards [eventually_ge_atTop D] with l hD
  intro J hr
  have hβ := q.setup.beta
  obtain ⟨c,hc,he⟩ := PointCut.split_from W φ m L B J (rateAt l) b.moving zero_lt_one
  obtain ⟨c',hc',he'⟩ := PointCut.positive W φ m L B J hT
    (PointCut.Look.budget_nonneg (rateAt l)) (inv_nonneg.mpr hβ.le)
  obtain ⟨e,hu,hc₀,h₁⟩ := hr (min c (min c' (β/8))) (by positivity)
  obtain ⟨hc₁,hc₂,hc₃⟩ := (show e.c ≤ c ∧ e.c ≤ c' ∧ e.c ≤ β/8 by
    simpa only [le_min_iff] using hc₀)
  have hh := h₁.profiles b.moving hu
    (lt_min (by linarith only [hc₃,hβ]) (by linarith only [hc₃,q.setup.short]))
  obtain ⟨M,_,hs⟩ := PointCut.small_from W φ m L B J e b.profiles b.moving hl hb hu zero_lt_one
  have hp := he e hu hc₁ (he' _ e hu hc₂ hh) (hs _)
  have ht := PointCut.control_from (first W φ m L J _ b.profiles b.moving hb hu)
    hp (h J _ e (hD.trans (le_max_right _ _)) hu)
  obtain ⟨_,h'⟩ := ht.prefix
  exact ⟨e,ht,fun _ hK => h'.mixedMode hb b hK (ht.mixed hb b)
    (fun _ => ht.retained_anchors hb b)⟩

end MeanPath
end Critical.Shield.Method
