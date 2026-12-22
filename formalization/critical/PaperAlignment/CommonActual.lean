import PaperAlignment.CommonPair

/-! Resolvent form of the rescaled kernel difference. The two insertion
histories enter linearly, with opposite signs. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}


open Alarm.OffBall Alarm.OffBall.Source MatrixSmoothing

def ActualPrices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J A : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1) (M : ℝ) : Prop :=
  Nonempty (Gauge W φ m B M) ∧
    ∀ (s : Gauge W φ m B M) (x : Trajectory.Body) (i : ℕ) (t : ℝ),
      Trajectory.Body.Safe β J M x → Face (s.sample x) t i →
      StrictPrefix (s.sample x) P i t A →
      ∃ (y : Contact (Space Ω) β), PricedEntry W (s.sample x) i ⌊(s.sample x).i.length⌋₊ M t y hσ hu

theorem actual_prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), Family m → 103 < m.H →
      β ≤ 10*q.δ → q.δ ≤ β → ∀ A J : ℝ, ∀ {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1),
        ∀ᶠ M in atTop, ActualPrices W φ m B J A hσ hσ' M := by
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
  filter_upwards [hv,(he J').scarce.heat_estimates hσ hσ'] with M ha' hp
  refine ⟨ha'.actual,?_⟩
  intro s x i t hx hf hc
  have hx' := safe_extend hx hj
  have hh' := strict_extend hc (show A ≤ (rateAt l).height φ β J' by linarith only [ha])
  have hs := (ha'.past s hx' hf (.inl hh')).1
  obtain ⟨y,hy⟩ := actual_on s hx hf
  have h : StripChoice W φ m B M x (s.sample x) := .inl ⟨s,rfl⟩
  exact ⟨y,actual_schedule s x,hf,hy,h.prepared hx hf hy,
    paid_points_record (s.valid hx) hf.bound hs,fun x₀ τ ht hl hh =>
      enlarge_estimate (hp s hx' hf hs (hh'.near hf) y hy x₀) ht hl hh⟩

def ActualKernels (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J A η : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1) (M : ℝ) : Prop :=
  Nonempty (Gauge W φ m B M) ∧
    ∀ (s v : Gauge W φ m B M) (x x' : Trajectory.Body) (i j : ℕ) (t : ℝ),
      Trajectory.Body.Safe β J M x → Trajectory.Body.Safe β J M x' → x.2 = x'.2 →
      Face (s.sample x) t i → Face (v.sample x') t j → t ≤ -(η*M)/2 →
      StrictPrefix (s.sample x) P i t A → StrictPrefix (v.sample x') P j t A →
      ∃ y z : Contact (Space Ω) β, Solution (s.sample x) i t y ∧
        Solution (v.sample x') j t z ∧ ∀ p : UnitTorus × UnitTorus,
          (∫ w, ‖paperHeatEntry y hσ hu w p - paperHeatEntry z hσ hu w p‖ ∂supply P) ≤
            Real.exp t^2*(|x.1-x'.1| * (heatConstant σ/β)^2 + 2*Real.exp (-(η*M)/20))

theorem paper_common_kernels (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hb : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), Family m → 103 < m.H →
      β ≤ 10*q.δ → q.δ ≤ β → ∀ A J η : ℝ, β ≤ η → η ≤ 1 →
      ∀ {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1),
        ∀ᶠ M in atTop, ActualKernels W φ m B J A η hσ hu M := by
  filter_upwards [actual_prices W φ hb] with B he
  intro q m d hh hd hδ A J η hη hη' σ hσ hu
  filter_upwards [he q m d hh hd hδ A J hσ hu,common_entry_comparison P q hσ hu hη hη']
    with M hp hk
  refine ⟨hp.1,?_⟩
  intro s v x x' i j t hx hx' he hi hj ht hc hc'
  obtain ⟨y,hy⟩ := hp.2 s x i t hx hi hc
  obtain ⟨z,hz⟩ := hp.2 v x' j t hx' hj hc'
  have ha : StripChoice W φ m B M x (s.sample x) := .inl ⟨s,rfl⟩
  have hb : StripChoice W φ m B M x' (v.sample x') := .inl ⟨v,rfl⟩
  exact ⟨y,z,hy.solution,hz.solution,hk hy hz (ha.pair hb s hx hx' he) ht⟩

#print axioms paper_common_kernels
end Critical.Shield.Reset
