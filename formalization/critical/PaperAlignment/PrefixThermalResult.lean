import PaperAlignment.PrefixThermalTerminal
import PaperAlignment.PrefixMirror

/-! Prefix estimates in the manuscript convention. For each fixed heat
fraction both cumulants, the thermal window and the point tails use
the same physical heat time. One testing list serves every fraction. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonHeatPrefixFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def ThermalRemainder (σ : ℝ) (hσ : 0 < σ) (hu : σ ≤ 1/16)
    (P : ProbabilityMeasure Ω) (a : Course (Space Ω) m) (k : ℕ) (x C D : ℝ) :=
  letI : PrefixWidth := ⟨σ,hσ,hu⟩
  MeanPath.PaperRemainder_σ P a k x C D

def ThermalPrefixAt (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B T : ℝ) (rates : Contact.Rates) :=
  ∀ {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1/16),
    ∀ J U : ℝ, 1 ≤ U → ∃ c C D : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 ≤ D ∧
    ∀ ε > (0:ℝ), ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
      AdmissibleRecord W φ q m L B J a →
      let g := coupling a.i.strength a.i.ε
      let A := rates.height φ β J * g^2
      ∀ k ≤ a.r.k,
        (withinCap a P A k → priorSafe a P k ∧ Simultaneous P a k T ∧ PricedPrefix W a k) ∧
        ∀ x ∈ a.r.arc k, nearCap a P A g k x →
          LowOrders a P k x g rates ∧ HeatTail hσ P a k x U c ∧
          |N*prefixVariance P a k x - Alarm.variance (prefixCoordinate a x)| < ε ∧
          |prefixJ P a k x - Mark.scalarJ a.x (prefixCoordinate a x)| < ε ∧
          ThermalRemainder σ hσ hu P a k x C D

theorem ThermalPrefixAt.basic (h : ThermalPrefixAt W φ m L B T rates) :
    PaperPrefixAt W φ m L B T rates := by
  intro σ hσ hu J U hU
  obtain ⟨c,C,D,hc,_,_,hs⟩ := h hσ hu J U hU
  refine ⟨c,hc,?_⟩
  filter_upwards [hs 1 zero_lt_one] with N hn a ha hr g A k hk
  obtain ⟨h₁,h₂⟩ := hn a ha hr k hk
  exact ⟨fun hcap => ⟨(h₁ hcap).1,(h₁ hcap).2.1⟩,
    fun x hx hcap => ⟨(h₂ x hx hcap).1,(h₂ x hx hcap).2.1⟩⟩

theorem paper_thermal_prefix (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (H T : ℝ) (hH : 0 ≤ H)
    (hL : 0 ≤ L+1) (hβ : β ≤ 1/100000000)
    (hδ : q.δ ≤ β) (hh : 103 < m.H) (hh' : m.H ≤ 104) :
    ∀ᶠ B in atTop, ∃ (a : Method q.setup) (b : Bank) (rates : Contact.Rates), a.H = m.H ∧ a.width.B = m.width.B ∧
      a.C = m.C ∧ a.probes = b.tests ∧ Nonempty (Family a) ∧
      ThermalPrefixAt W φ a L B T rates ∧
      ∀ {σ : ℝ} (hσ : 0 < σ), σ ≤ 1/16 → FrameSelection W φ a L B H rates hσ := by
  filter_upwards [eventually_gt_atTop (0:ℝ),OffBall.clipping W φ hH] with B hB hclip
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
  obtain ⟨l,hl,hsq⟩ := ((MeanPath.fixed_points W φ a L hL hf hB talenti_sharp_sobolev_four).and
    (selection_squares_closed W φ a L hL hB hβ hδ hh hf hclip)).exists

  suffices hh₀ : ThermalPrefixAt W φ a L B T (rateAt l) from
    ⟨a,bank hc d i,rateAt l,rfl,rfl,rfl,rfl,⟨hf⟩,hh₀,
      fun {_} hσ hu' => PaperPrefixAt.frames (T:=T) (ThermalPrefixAt.basic hh₀)
        (SquareSelectionAt.spatial (hsq hσ hu'))⟩
  intro σ hσ hu' J U hU
  obtain ⟨f,hf₀,hw'⟩ := thermal_window hσ hu' hU W φ a L B J hf.profiles hf.moving
  obtain ⟨e,hef,hez,he,hm⟩ := hl J f hf₀
  obtain ⟨c,hc₀,hw⟩ := hw' he hef hez.le
  letI : PrefixWidth := ⟨σ,hσ,hu'⟩
  obtain ⟨f',hf',hcomb⟩ := coupled_window W φ a L B J hf.profiles hf.moving
  obtain ⟨e',hef',hez',he',_⟩ := hl J f' hf'
  obtain ⟨r,hr₀,hc'⟩ := hcomb he' hef' hez'.le
  obtain ⟨C,D,hC,hD,hrem⟩ := MeanPath.prefix_remainder_σ hc' hr₀ hf.profiles hf.moving hB
  refine ⟨c,C,D,hc₀,hC,hD,?_⟩
  have htr := MeanPath.trusted hL hB hf hh hK hx talenti_sharp_sobolev_four he (hm K hu)

  intro ε hε
  filter_upwards [htr,hi.all_centers he,hw,
    he.uniform_face_variance hez.le hf.profiles hf.moving hB ε hε,
    he.uniform_face_mark hB hf ε hε,hrem] with N hn hn' hd hv hj hfees a hlen hr g A k hk
  constructor
  · intro hcap
    have hu' := hn a hlen hr k hk hcap
    exact ⟨hu',hn' a hlen hr k hk hcap hu',fun _ h u => priced_cells hr.origin hk hu' h u⟩
  · intro x hxa hcap
    have hsafe := hn a hlen hr k hk hcap.1
    obtain ⟨hlo,hhi⟩ := hd a hlen hr k hk x hxa hcap hsafe
    exact ⟨hlo,hhi,hv hlen hr k hk hsafe x hxa hcap,hj hlen hr k hk hsafe x hxa hcap,
      hfees hlen hr k hk hsafe x hxa hcap⟩

end Critical.Shield.Alarm.Selection

#print axioms Critical.Shield.Alarm.Selection.paper_thermal_prefix
