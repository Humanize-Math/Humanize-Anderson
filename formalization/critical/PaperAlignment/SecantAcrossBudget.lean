import PaperAlignment.SecantMeasured
import PaperAlignment.CommonAnchorCross

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantAcrossVelocityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



open Reset

variable {q' : Plan β} {m' : Method q'.setup} {v' : Gauge W φ m' B L}
variable [StandardBorelSpace Ω] [Nonempty Ω]

def CrossBudget (v : Gauge W φ m B L) (v' : Gauge W φ m' B L) (N J R ε : ℝ) : Prop :=
  ∀ (b x z : State), x ∈ v.ReadingDomain N J R ε b → z ∈ v'.ReadingDomain N J R ε b →
    x.2 = z.2 → ‖v.normalizedReadout N b x - v'.normalizedReadout N b z‖ ≤ Real.exp (-(2*(1/400))*N)

theorem cross_budgets (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q q' : Plan β) (m : Method q.setup) (m' : Method q'.setup),
      Family m → 103 < m.H → β ≤ 10*q.δ → q.δ ≤ β →
      Family m' → 103 < m'.H → β ≤ 10*q'.δ → q'.δ ≤ β →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ ε > (0:ℝ),
      ∀ᶠ N in atTop, ∀ {L} (v : Gauge W φ m B L) (v' : Gauge W φ m' B L), N ≤ L → L ≤ 2*N →
        v.CrossBudget v' N J R ε := by
  filter_upwards [paper_mass_across W φ hu,chord_anchor_small W φ hu,eventually_gt_atTop (0:ℝ)]
    with B ha hf hb q q' m m' d hh hd hδ d' hh' hd' hδ'
  have hc := Trajectory.Chart.clock_family (W:=W) (φ:=φ) d hh hb hδ hu
  have hc' := Trajectory.Chart.clock_family (W:=W) (φ:=φ) d' hh' hb hδ' hu
  filter_upwards [hc,hc',eventually_gt_atTop (0:ℝ)] with R h₁ h₂ hr
  filter_upwards [h₁,h₂] with J ⟨_,_,_,h,hg⟩ ⟨_,_,_,h',hg'⟩ ε he
  obtain ⟨L₀,hL⟩ := eventually_atTop.mp
    (ha q q' m m' d hh hd hδ d' hh' hd' hδ' (5*R+1) J (by positivity))
  have he' := half_pos he
  filter_upwards [price_absorbed,eventually_ge_atTop (2:ℝ),eventually_ge_atTop L₀,
    eventually_ge_atTop (chordMassPrice β R),power_window hu he' (site_power_uniform h hb hu d he') hg,
    power_window hu he' (site_power_uniform h' hb hu d' he') hg',
    hf q q' m m' d hh hd hδ d' hh' hd' hδ' R J] with N hp hn h₀ hk hw hw' hj
  intro L v v' hl ht b x z hx hz he'
  have hN : 0 < N := by linarith only [hn]
  have hh := paid_mass (hL L (h₀.trans hl)) hu hr hx.1 hz.1 he' hx.2.1 hz.2.1
  have hc : |x.1-z.1| ≤ Real.exp (N/500) := by
    refine hh.trans ((mul_le_of_le_one_left (Real.exp_pos _).le
      ((div_le_one v.pos).mpr (hk.trans hl))).trans (Real.exp_le_exp.mpr ?_))
    linarith only [mul_le_mul_of_nonneg_right hu v.pos.le,ht,hN]
  obtain ⟨hb,hg,h₁,h₂⟩ := reading_bounds hw hu he hn hl ht hx
  obtain ⟨_,_,h₃,h₄⟩ := reading_bounds hw' hu he hn hl ht hz
  obtain ⟨hv,hm⟩ := hj v v' hl ht hx.1 hz.1 he' hx.2.1 hz.2.1 b
    (fun i j => (hg i j).trans (by linarith only [q.beta]))
  exact (normalized_lip hN h₁ h₃ h₂ h₄ hm hv).trans (hp _ hc)

end Gauge
end Critical.Shield.Method.Vary
