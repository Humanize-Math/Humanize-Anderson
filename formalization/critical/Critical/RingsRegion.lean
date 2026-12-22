import Critical.RingsResponse

/-! The two comparison radii use different exponents. The same
choice of the physical clipping threshold works at both radii. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ringsRegionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 192000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}

open Trajectory.Body.Link OffBall

def Transverse (v : Gauge W φ m B (scale j)) (J R A D₀ T : ℝ) : Prop :=
  v.Region J R A D₀ T ∧ ∀ {p z : Record.Box}, Ends β D₀ j p z →
    ∃ κ C, v.Motion (curve j p z) (low (scale j) T) (high (scale j) T) R κ C

theorem transverse {R A D₀ T : ℝ} {v : Gauge W φ m B (scale j)}
    (w : v.Region J R A D₀ T) (ha : 5*R ≤ A)
    {norms : Collar.normalized m} (hr : v.Responds norms J R) :
    v.Transverse J R A D₀ T := by
  refine ⟨w,?_⟩
  intro p z a
  exact w.motion a norms (w.filtered a ha hr)

theorem half_clip (h : Clipping W φ (|m.badRate|+12) B) :
    Clipping W φ (|m.half.badRate|+12) B := by
  have hp := m.gain_nonneg switch_exists.choose_spec.1.le
  have hg := q.setup.ratio
  have hm := q.setup.nonneg
  have hlog : 0 < Real.log (1+q.setup.g) := Real.log_pos (by linarith only [hg])
  have hn : 0 ≤ m.uniformRate switch_exists.choose := by unfold uniformRate; positivity
  have hh : |m.half.badRate| ≤ |m.badRate| := by
    change |2*m.uniformRate switch_exists.choose + β/2| ≤
      |2*m.uniformRate switch_exists.choose + β|
    have := q.beta
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*m.uniformRate switch_exists.choose + β/2),
      abs_of_nonneg (by positivity : 0 ≤ 2*m.uniformRate switch_exists.choose + β)]
    linarith only [q.beta]
  obtain ⟨T,ht⟩ := h
  exact ⟨T,fun i hi hg => (ht i hi hg).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith only [hh]) i.length_pos.le))⟩

private theorem price_nonneg (φ : UnitTorusMollifier) (hb : 0 < B) {R : ℝ} (hr : 0 < R) :
    0 ≤ massPrice φ B R := by
  unfold massPrice massLimit
  positivity

theorem transverse_regions (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (d : Family m)
    (norms : Collar.normalized m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (hc : Clipping W φ 64 B) (hc' : Clipping W φ (|m.badRate|+12) B) :
    ∀ᶠ R in atTop, ∀ᶠ T in atTop, ∀ᶠ J in atTop, ∃ A A' : ℝ,
      ∀ D₀ : ℝ, ∀ᶠ j in atTop,
        (∀ s : Gauge W φ m B (scale j), s.Transverse J R A D₀ T) ∧
        (∀ s : Gauge W φ m.half B (scale (j+1)), s.Transverse J R A' D₀ T) := by
  have hh' : 103 < m.half.H := hh
  have hd' : q.half.δ ≤ 2*(β/2) := by rw [show 2*(β/2) = β by ring]; exact hδ
  filter_upwards [response W φ m d norms hh hb (by linarith only [hδ,q.beta]) hu hT hc hc',
    response W φ m.half d.half norms hh' hb hd' (by linarith only [hu,q.beta]) hT hc
      (half_clip hc'),eventually_gt_atTop (0:ℝ)] with R hR hR' hr
  filter_upwards [eventually_gt_atTop (massPrice φ B R*(2*Real.pi)^2)] with T ht
  filter_upwards [hR,hR',eventually_gt_atTop T] with J ⟨A,h₀,hA⟩ ⟨A',h₀',hA'⟩ hJ
  refine ⟨A,A',?_⟩
  intro D₀
  have he := Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (2*(φ.radius+3)))
  have hs : Tendsto (fun j => scale (j+1)) atTop atTop :=
    scale_tendsto.comp (tendsto_add_atTop_nat 1)
  filter_upwards [scale_tendsto.eventually hA,hs.eventually hA',
    scale_tendsto.eventually he,hs.eventually he,
    scale_tendsto.eventually (Link.sufficient D₀ T),hs.eventually (Link.sufficient D₀ T)]
    with j h₁ h₂ e₁ e₂ w₁ w₂
  exact ⟨fun s => transverse ⟨(h₁ s).1,w₁,price_nonneg φ hb hr,ht,hJ,by linarith only [hu],e₁⟩
      h₀ (h₁ s).2,
    fun s => transverse ⟨(h₂ s).1,w₂,price_nonneg φ hb hr,ht,hJ,by linarith only [hu],e₂⟩
      h₀' (h₂ s).2⟩

end Gauge
end Critical.Shield.Method.Vary

