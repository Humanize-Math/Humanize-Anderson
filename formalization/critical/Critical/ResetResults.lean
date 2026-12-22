import Critical.ResetChargeLimit
import Critical.ResetPayments
import Critical.RadialTrust

/-! At an integer change both physical solutions are compared using
the same bottom field. The initial face on the rolling side has no
earlier masks and needs no a priori height bound. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 105000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact Topology
variable {A R : ℝ}

theorem incoming_of_available (hR : 0 < R) (hA : 6*R ≤ A)
    (h : ∀ᶠ M in atTop, Available W φ m B J A M) :
    ∀ᶠ N in atTop, IncomingFacts W φ m B J R N := by
  obtain ⟨N₀,h₀⟩ := eventually_atTop.1 h
  obtain ⟨N₁,h₁⟩ := eventually_atTop.1 (small_error W φ q m)
  obtain ⟨N₂,h₂⟩ := eventually_atTop.1 (fixed_compare P q)
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop N₁,eventually_ge_atTop N₂]
    with N hn hn' hn''
  refine ⟨?_,?_,?_⟩
  · intro L M hL hM g v z hz i j t ht hi hj hu hc
    have hl := (Nat.lt_floor_add_one L).le.trans_eq hM.symm
    have hv := h₀ M (hn.trans (hL.trans hl))
    obtain ⟨d⟩ := select g hM (fun u hul => h₀ u (hn.trans (hL.trans hul))) hz ht hi
      (hc.imp_left (fun h => h.strict hR hA))
    have he := hu.near hR hA hj
    have hs := (hv.reliable v hz).2 _ hj.bound he.1
    have hh := hv.localBounds v hz hj hs he
    exact h₁ M (hn'.trans (hL.trans hl)) g v hl hM.le hz hi hj (d.paid_end hi.bound) hs
      (d.managed hi) (fun y hy => charge_rms hy.response (hh y hy).1)
  · intro L M hL hM g z hz i hi t ht hc
    have hface : Face (g.rolling M z) t i := ⟨hi.le,g.grid.arc_right i⟩
    obtain ⟨d⟩ := select g hM (fun u hul => h₀ u (hn.trans (hL.trans hul))) hz ht hface
      (.inl (hc.strict hR hA))
    exact d.jump_end hi.le hface.inside ⟨hi,g.grid.arc_left _⟩
  · intro L M hL hM g v z hz i j t ht hi hj hu hc y w hy hw
    have hl := (Nat.lt_floor_add_one L).le.trans_eq hM.symm
    have hv := h₀ M (hn.trans (hL.trans hl))
    obtain ⟨d⟩ := select g hM (fun u hul => h₀ u (hn.trans (hL.trans hul))) hz ht hi
      (.inl (hc.strict hR hA))
    have hn' := hu.near hR hA hj
    have hs := (hv.reliable v hz).2 _ hj.bound hn'.1
    have hh := hv.localBounds v hz hj hs hn'
    obtain ⟨_,he,hf⟩ := clocks g v z hl hM.le
    have ha : Screen.Near y.a β := by
      rw [hy.symbol]
      exact rolling_near g hl hz hv.small
    have hb : Screen.Near w.a β := by
      rw [hw.symbol,← he.symbol,← hy.symbol]
      exact ha
    exact h₂ M (hn''.trans (hL.trans hl)) (rolling_schedule g z hl hM.le)
      (actual_schedule v z) he hf hi.bound hj.bound hy hw ha (d.paid_end hi.bound)
      (paid_record (v.valid hz) hj.bound hs) (d.fixed hi hy ha)
      (charge_rms (hw.fixed_bound hb) (hh w hw).2)

theorem incoming (rates : Contact.Rates) (hR : 0 < R) (hA : 6*R ≤ rates.height φ β J)
    (hG : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (h : ∀ᶠ M in atTop, ∀ (s : Gauge W φ m B M) {x},
      Trajectory.Body.Safe β J M x → Reliable (s.sample x) P (rates.height φ β J))
    (hc : Control W φ m B J (rates.height φ β J))
    (hf : FixedControl W φ m B J (rates.height φ β J)) :
    ∀ᶠ N in atTop, IncomingFacts W φ m B J R N := by
  refine incoming_of_available hR hA ?_
  have hlim : Tendsto (fun M => 1 / Real.sqrt M) atTop (𝓝 (0:ℝ)) := by
    have hs : Tendsto Real.sqrt atTop atTop := by
      refine tendsto_atTop.2 (fun r => ?_)
      filter_upwards [eventually_ge_atTop (r^2)] with t ht
      exact Real.le_sqrt_of_sq_le ht
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hs
  filter_upwards [hG,h,hc.estimate,hf.estimate,
    hlim.eventually (ge_mem_nhds (show (0:ℝ) < β/256 by have := q.beta; positivity)),
    Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (2*(φ.radius+3)))]
    with M hg hr hb hfixed hsmall hφ
  refine ⟨hsmall,hg,hr,?_,?_⟩
  · intro s x hx
    apply MeanPath.initial_below (s.valid hx) _ rates
    rwa [s.at_length]
  · intro s x i t hx he hp hn y hy
    exact ⟨hb s hx he hp hn y hy,hfixed s hx he hp hn y hy⟩

end Critical.Shield.Reset
