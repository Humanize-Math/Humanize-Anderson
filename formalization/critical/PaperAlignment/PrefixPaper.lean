import PaperAlignment.PrefixWindows

/-! A common finite table at a prescribed exponential price. The
same list and cap work for each fixed smoothing parameter in
(0,1/16], including the range in the manuscript. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance paperThresholdFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β B : ℝ} {q : Plan β}

open Alarm Topology Alarm.Mass Alarm.Mass.Force Set OffBall.Source.Scan
namespace MeanPath

private theorem scaled_points (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L : ℝ) (hl : 0 ≤ L+1)
    (b : Family m) (hb : 0 < B) (hT : TalentiSharpSobolev4) :
    ∀ᶠ l in atTop, ∀ J f : ℝ, 0 < f →
      ∃ e : TailRange, e.f = f ∧ e.z = 1 ∧ PeelControl W φ q m L B J (rateAt l) e ∧
        ∀ K : ℝ, 1 < (β/6)^(1/4:ℝ)*K → PrefixMode W φ q m L B J K (rateAt l) := by
  obtain ⟨D,_,h⟩ := uniform_pair_step W φ m L b.profiles b.moving hb
  filter_upwards [eventually_ge_atTop D] with l hD

  intro J f hf
  obtain ⟨c,hc,he⟩ := PointCut.complete_from W φ m L B J (rateAt l)
    b.profiles b.moving hT zero_lt_one
  let e : TailRange := ⟨f,1,c,hf,zero_lt_one,hc⟩
  have hu : e.z ≤ 1 := le_rfl
  obtain ⟨_,_,hs⟩ := PointCut.small_from W φ m L B J e b.profiles b.moving hl hb hu zero_lt_one
  obtain ⟨_,hp⟩ := he e hu le_rfl (hs _)
  have ht := PointCut.control_from (first W φ m L J _ b.profiles b.moving hb hu)
    hp (h J _ e (hD.trans (le_max_right _ _)) hu)
  obtain ⟨_,h'⟩ := ht.prefix
  exact ⟨e,rfl,rfl,ht,fun _ hK => h'.mixedMode hb b hK (ht.mixed hb b)
    (fun _ => ht.retained_anchors hb b)⟩

end MeanPath
end Critical.Shield.Method

namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L T : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange} {a : Course (Space Ω) m}
  {k j : ℕ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget MeanPath

def PaperPrefix (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B T : ℝ) :=
  ∃ rates : Contact.Rates, ∀ {σ : ℝ} (hσ : 0 < σ), σ ≤ 1/16 →
    ∀ J U : ℝ, 1 ≤ U → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
      AdmissibleRecord W φ q m L B J a →
      let g := coupling a.i.strength a.i.ε
      let A := rates.height φ β J * g^2
      ∀ k ≤ a.r.k,
        (withinCap a P A k → priorSafe a P k ∧ Simultaneous P a k T) ∧
        ∀ x ∈ a.r.arc k, nearCap a P A g k x →
          LowOrders a P k x g rates ∧ HeatTail hσ P a k x U c

theorem paper_prefix (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (T : ℝ)
    (hL : 0 ≤ L+1) (hB : 0 < B) (hβ : β ≤ 1/100000000)
    (hδ : q.δ ≤ β) (hh : 103 < m.H) (hh' : m.H ≤ 104) :
    ∃ (a : Method q.setup) (b : Bank), a.H = m.H ∧ a.width.B = m.width.B ∧
      a.C = m.C ∧ a.probes = b.tests ∧ Nonempty (Family a) ∧ PaperPrefix W φ a L B T := by
  obtain ⟨K,hK,hu,h⟩ := capacity q.beta hβ
  have hc : 0 ≤ m.width.B := le_trans (by norm_num) m.width.wide
  obtain ⟨d⟩ := Direct.exists_list
  have hK' := zero_lt_one.trans_le hK
  have hs : K*(8*(10*q.setup.δ)*(2*Shield.Frozen.margin m.H+1)) < 1 := by
    change K*(8*(10*q.δ)*(2*Shield.Frozen.margin m.H+1)) < 1
    have hβ' := q.beta
    have hd := q.pos
    have hH := m.pos
    refine lt_of_le_of_lt ?_ h
    unfold Shield.Frozen.margin
    gcongr
  have hx : 8*(10*q.setup.δ)*K < 1/100 := by
    change 8*(10*q.δ)*K < 1/100
    have hd := mul_le_mul_of_nonneg_right hδ hK'.le
    have hpos := mul_pos q.beta hK'
    unfold Shield.Frozen.margin at h
    linarith only [hd,h,hpos]
  obtain ⟨i,hi⟩ := (finite_scores W φ m (T+10)
    hL hB talenti_sharp_sobolev_four hK hu hs hc d).exists
  let a := method hc d i m
  have hf : Family a := family hc d i m
  obtain ⟨l,hl⟩ := (MeanPath.scaled_points W φ a L hL hf hB talenti_sharp_sobolev_four).exists
  refine ⟨a,bank hc d i,rfl,rfl,rfl,rfl,⟨hf⟩,rateAt l,?_⟩
  intro σ hσ hu' J U hU
  obtain ⟨f,hf₀,hw'⟩ := thermal_window hσ hu' hU W φ a L B J hf.profiles hf.moving
  obtain ⟨e,hef,hez,he,hm⟩ := hl J f hf₀
  obtain ⟨c,hc₀,hw⟩ := hw' he hef hez.le
  refine ⟨c,hc₀,?_⟩
  have htr := MeanPath.trusted hL hB hf hh hK hx talenti_sharp_sobolev_four he (hm K hu)
  filter_upwards [htr,hi.all_centers he,hw] with N hn hn' hd a hlen hr g A k hk
  constructor
  · intro hcap
    have hu' := hn a hlen hr k hk hcap
    exact ⟨hu',hn' a hlen hr k hk hcap hu'⟩
  · intro x hxa hcap
    exact hd a hlen hr k hk x hxa hcap (hn a hlen hr k hk hcap.1)

end Critical.Shield.Alarm.Selection

#print axioms Critical.Shield.Alarm.Selection.paper_prefix