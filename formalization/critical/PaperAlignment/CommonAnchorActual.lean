import PaperAlignment.CommonAnchorHeat

/-! Smoothing with the chosen reference, uniformly for all contacts on a face. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAnchorActualUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {q' : Plan β} {m' : Method q'.setup}
variable {b : Course (Space Ω) m'} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open MatrixSmoothing
variable {σ A : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1}

open Alarm.OffBall Alarm.OffBall.Source
open Shield.Spatial (anchorField)

def AnchorHeatRMS (P : ProbabilityMeasure Ω) (a : Course (Space Ω) m) (i : ℕ) (t M : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1) :=
  ∀ y, Solution a i t y → ∀ (p : Reference y) (u : UnitTorus) (τ : ℝ),
    0 < τ → a.τ ≤ 9*τ → 24*Real.sqrt τ ≤ 1/2 →
    GoodRMS (supply P) (anchorField p hσ hu u) τ β M

def AnchorHeatPrices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J A : ℝ)
    (M : ℝ) {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1) : Prop :=
  Nonempty (Gauge W φ m B M) ∧
    ∀ (s : Gauge W φ m B M) (x : Trajectory.Body) (i : ℕ) (t : ℝ),
      Trajectory.Body.Safe β J M x → Face (s.sample x) t i →
      StrictPrefix (s.sample x) P i t A →
      AnchorHeatRMS P (s.sample x) i t M hσ hu

theorem anchor_heat_prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), Family m → 103 < m.H →
      β ≤ 10*q.δ → q.δ ≤ β → ∀ A J : ℝ, ∀ {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1),
        ∀ᶠ M in atTop, AnchorHeatPrices W φ m B J A M hσ hσ' := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [Gauge.exists_large (β := β) W φ,
    OffBall.clipping W φ (by norm_num : (0:ℝ) ≤ 64),eventually_gt_atTop (0:ℝ)]
    with B hg hc hb
  intro q m d hh hd hδ A J σ hσ hσ'
  obtain ⟨l,he,hi⟩ := ((Shield.Spatial.all_scarce W φ m 2 (by norm_num) d hh hb hc hδ hu hT).and
    (all_inward W φ m 2 (by norm_num) d hh hb hδ hu hT)).exists
  obtain ⟨R,hR⟩ := hi.exists
  obtain ⟨J',hJ,ha,hj⟩ := (hR.and ((Vary.large_height φ (rateAt l) q.beta (A/4)).and
    (eventually_ge_atTop J))).exists
  have hv := ready_grid (hg q m hd) (he J') (by
    filter_upwards [hJ] with M hm
    intro v x hx
    exact (hm _ (v.at_length x) (v.valid hx)).reliable)
  filter_upwards [hv,(he J').scarce.anchor_heat_estimates hσ hσ'] with M ha' hp
  refine ⟨ha'.actual,?_⟩
  intro s x i t hx hf hc
  have hx' := safe_extend hx hj
  have hh' := strict_extend hc (show A ≤ (rateAt l).height φ β J' by linarith only [ha])
  have hs := (ha'.past s hx' hf (.inl hh')).1
  intro y hy r u τ ht hl hh
  exact enlarge_estimate (hp s hx' hf hs (hh'.near hf) y hy r u) ht hl hh

theorem AnchorHeatPrices.interior (h : AnchorHeatPrices W φ m B J A M hσ hu)
    (s : Gauge W φ m B N) (hx : Trajectory.Body.Safe β J M x)
    (hl : N ≤ M) (he : ⌊M⌋₊ = ⌊N⌋₊) (ht : t < -β*M)
    (hf : Face (s.rolling M x) t i)
    (hc : StrictPrefix (s.rolling M x) P i t A) :
    AnchorHeatRMS P (s.rolling M x) i t M hσ hu := by
  obtain ⟨s'⟩ := h.1
  obtain ⟨hf',hh⟩ := rolling_face s s' x hl he ht hf
  have ha := s.rolling_sync s' x hl he
  intro y hz p u r hr hv hg
  have he' : Solution (s'.sample x) i t y :=
    ⟨hz.symbol.trans ha.symbol,hz.phase.trans (ha.phase i hh),
      hz.time,hz.short,hz.unit,hz.potential⟩
  rw [ha.start] at hv
  exact h.2 s' x i t hx hf' (hc.transfer ha hf hf' hh) y he' p u r hr hv hg

end Critical.Shield.Reset
