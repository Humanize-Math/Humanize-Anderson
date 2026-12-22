import PaperAlignment.PrefixAll
import Critical.RadialTrust
import Critical.RadialUnconditional

/-! Prefix estimates for a fixed arbitrary exponential price. Choose
the finite probe table before the length threshold and the mass window.
The prior relaxed probabilities are conclusions of the argument. -/
noncomputable section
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

def GoodPrefix (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B T : ℝ) :=
  ∃ rates : Contact.Rates, ∀ J : ℝ,
    (∃ e : TailRange, PrefixControl W φ q m L B J rates e) ∧
    ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
      AdmissibleRecord W φ q m L B J a → ∀ k ≤ a.r.k,
      withinCap a P (rates.height φ β J * a.i.variance) k →
      priorSafe a P k ∧ Simultaneous P a k T

theorem finite_prefix (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (T : ℝ)
    (hL : 0 ≤ L+1) (hB : 0 < B) (hβ : β ≤ 1/100000000)
    (hδ : q.δ ≤ β) (hh : 103 < m.H) (hh' : m.H ≤ 104) :
    ∃ (a : Method q.setup) (b : Bank), a.H = m.H ∧ a.width.B = m.width.B ∧
      a.C = m.C ∧ a.probes = b.tests ∧ Nonempty (Family a) ∧ GoodPrefix W φ a L B T := by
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
  obtain ⟨l,hl⟩ := (uniform_closed W φ a L hL hf hB talenti_sharp_sobolev_four).exists
  refine ⟨a,bank hc d i,rfl,rfl,rfl,rfl,⟨hf⟩,rateAt l,?_⟩
  intro J
  obtain ⟨e,he,hm⟩ := hl J
  refine ⟨he.prefix,?_⟩
  have htr := MeanPath.trusted hL hB hf hh hK hx talenti_sharp_sobolev_four he (hm K hu)
  filter_upwards [htr,hi.all_centers he] with N hn hn' c hlen hr k hk hcap
  have hu' := hn c hlen hr k hk hcap
  exact ⟨hu',hn' c hlen hr k hk hcap hu'⟩

end Critical.Shield.Alarm.Selection

#print axioms Critical.Shield.Alarm.Selection.finite_prefix