import Critical.RadialPair
import Critical.MeanResidual
import Critical.AlarmPriorCubic
import Critical.AlarmFluxMixClose
import Critical.JointHighLong
import Critical.JointCellInduction

/-! The covariance rate may be fixed before the shooting interval.
The small threshold estimates are only needed for large spatial constants. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance radialAssemblyFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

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



open OffBall.Source

def MarkInput (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (r : Contact.Rates) : Prop :=
  ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)),
    Tendsto (length v) atTop atTop → (∀ n, ObservedRecord W φ q m L B J r (v n).p (v n).j) →
    Timing v → ∀ step : ∀ n, (v n).Retained, Mark.FirstMark step

def LocalResidual (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (r : Contact.Rates) : Prop :=
  MarkInput W φ m L B J r ∧
    ∃ d > 0, ∀ c > 0, ∃ (e : TailRange) (K₀ : ℝ),
      e.z ≤ 1 ∧ e.c ≤ c ∧ PointCut.LongStep W φ m L B J r e ∧
        PointCut.SmallFrom W φ m L B J r e d K₀

theorem mark_mode (h : MarkInput W φ m L B J rates) (d : Family m)
    (hb : 0 < B) (hK : 1 < (β/6)^(1/4:ℝ)*K) (ht : PeelControl W φ q m L B J rates e) :
    PrefixMode W φ q m L B J K rates := by
  obtain ⟨e',h'⟩ := ht.prefix
  refine h'.mixedMode hb d hK ?_ (fun _ => ht.retained_anchors hb d)
  intro v hv ha t step
  obtain ⟨r⟩ := AdmissibleRecord.reference hv (fun n => (ha n).1)
  have hc := h'.capped hv ha
  have ho := fun n => (ha n).1.origin
  have hu := min_le_right e'.z (1:ℝ)
  have hz := lt_min e'.top zero_lt_one
  have hm := (h v hv ha t step).third d.profiles d.moving e'.strength hz hu e'.rate ho hv hc
  have hs := hm.smooth (ht.retained_anchors hb d hv ha step) r ho hv
    d.profiles hz hu e'.rate e'.strength hc
  exact hs.anchors d.profiles d.moving hv r (ht.retained_anchors hb d hv ha step) ho

theorem uniform_local (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L : ℝ)
    (b : Family m) (hb : 0 < B) (hT : TalentiSharpSobolev4) :
    ∀ᶠ l in atTop, ∀ J : ℝ, LocalResidual W φ m L B J (rateAt l) →
      ∃ e : TailRange, PeelControl W φ q m L B J (rateAt l) e ∧
        ∀ K : ℝ, 1 < (β/6)^(1/4:ℝ)*K → PrefixMode W φ q m L B J K (rateAt l) := by
  obtain ⟨D,_,h⟩ := uniform_pair_step W φ m L b.profiles b.moving hb
  filter_upwards [eventually_ge_atTop D] with l hl
  rintro J ⟨hs,d,hd,hr⟩
  have hβ := q.setup.beta
  obtain ⟨c,hc,he⟩ := PointCut.split_from W φ m L B J (rateAt l) b.moving hd
  obtain ⟨c',hc',he'⟩ := PointCut.positive W φ m L B J hT
    (PointCut.Look.budget_nonneg (rateAt l)) (inv_nonneg.mpr hβ.le)
  obtain ⟨e,M,hu,hc₀,h₁,h₂⟩ := hr (min c (min c' (β/8))) (by positivity)
  obtain ⟨hc₁,hc₂,hc₃⟩ := (show e.c ≤ c ∧ e.c ≤ c' ∧ e.c ≤ β/8 by
    simpa only [le_min_iff] using hc₀)
  have hh := h₁.profiles b.moving hu
    (lt_min (by linarith only [hc₃,hβ]) (by linarith only [hc₃,q.setup.short]))
  have hp := he e hu hc₁ (he' _ e hu hc₂ hh) h₂
  have ht := PointCut.control_from (first W φ m L J _ b.profiles b.moving hb hu)
    hp (h J _ e (hl.trans (le_max_right _ _)) hu)
  exact ⟨e,ht,fun _ hK => mark_mode hs b hb hK ht⟩

end MeanPath
end Critical.Shield.Method
