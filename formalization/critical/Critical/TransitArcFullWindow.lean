import Critical.RingsRegion
import Critical.TransitSameMode


/-! The two comparison radii use different exponents. The same
choice of the physical clipping threshold works at both radii. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fullWindowFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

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


def FullWindow (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R T : ℝ) : Prop :=
  ∀ᶠ J in atTop, ∃ A A' : ℝ, 5*R ≤ A ∧ 5*R ≤ A' ∧
      ∀ D₀ : ℝ, ∀ᶠ j in atTop,
        (∀ s : Gauge W φ m B (scale j), s.Transverse J R A D₀ T) ∧
        (∀ s : Gauge W φ m.half B (scale (j+1)), s.Transverse J R A' D₀ T)

theorem FullWindow.fast {R T : ℝ} (h : FullWindow W φ m B R T) :
    FastWindow W φ m B R T := by
  filter_upwards [h] with J ⟨A,A',_,_,hh⟩
  exact ⟨A,A',hh⟩

theorem full_windows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (d : Family m)
    (norms : Collar.normalized m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (hc : Clipping W φ 64 B) (hc' : Clipping W φ (|m.badRate|+12) B) :
    ∀ᶠ R in atTop, ∀ᶠ T in atTop, FullWindow W φ m B R T := by
  have hh' : 103 < m.half.H := hh
  have hd' : q.half.δ ≤ 2*(β/2) := by rw [show 2*(β/2) = β by ring]; exact hδ
  filter_upwards [response W φ m d norms hh hb (by linarith only [hδ,q.beta]) hu hT hc hc',
    response W φ m.half d.half norms hh' hb hd' (by linarith only [hu,q.beta]) hT hc
      (half_clip hc'),eventually_gt_atTop (0:ℝ)] with R hR hR' hr
  filter_upwards [eventually_gt_atTop (massPrice φ B R*(2*Real.pi)^2)] with T ht
  filter_upwards [hR,hR',eventually_gt_atTop T] with J ⟨A,h₀,hA⟩ ⟨A',h₀',hA'⟩ hJ
  refine ⟨A,A',h₀,h₀',?_⟩
  intro D₀
  have he := Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (2*(φ.radius+3)))
  have hs : Tendsto (fun j => scale (j+1)) atTop atTop :=
    scale_tendsto.comp (tendsto_add_atTop_nat 1)
  filter_upwards [scale_tendsto.eventually hA,hs.eventually hA',
    scale_tendsto.eventually he,hs.eventually he,
    scale_tendsto.eventually (Link.sufficient D₀ T),hs.eventually (Link.sufficient D₀ T)]
    with j h₁ h₂ e₁ e₂ w₁ w₂
  exact ⟨fun s => transverse ⟨(h₁ s).1,w₁,(by unfold massPrice massLimit; positivity),ht,hJ,by linarith only [hu],e₁⟩
      h₀ (h₁ s).2,
    fun s => transverse ⟨(h₂ s).1,w₂,(by unfold massPrice massLimit; positivity),ht,hJ,by linarith only [hu],e₂⟩
      h₀' (h₂ s).2⟩


end Gauge
end Critical.Shield.Method.Vary
