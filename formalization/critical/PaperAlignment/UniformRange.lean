import PaperAlignment.UniformSupply
import PaperAlignment.SecantRawWindows
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance uniformRangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1000000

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



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

open Tangent
open Trajectory (RightSlope)
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {Q X σ : ℝ} {e : State}
local notation "line₀" => secantPath p z c k i
local notation "pt₀" => secantInput L (line₀) r

open Tangent.Radii Tangent.Cylindrical.Local.Lattice
variable {θ S U V M : ℝ} {f : ℝ → State} {h : v.Room (-L,f r,0)}
variable {hb : β ≤ 1/100000000}

private theorem uniform_window_decay :
    ∀ᶠ A : ℝ in atTop, 12*A ≤ Real.exp (5*A) ∧ A^(1/50:ℝ) ≤ A/4 := by
  have ht := tendsto_rpow_atTop (by norm_num : (0:ℝ)<49/50)
  filter_upwards [ht.eventually (eventually_ge_atTop (4:ℝ)),
    eventually_ge_atTop (1:ℝ)] with A ht ha
  have hp := zero_lt_one.trans_le ha
  constructor
  · have hh := pow_le_pow_left₀ (show 0 ≤ 5*A/2+1 by positivity)
      (Real.add_one_le_exp (5*A/2)) 2
    rw [sq (Real.exp _),← Real.exp_add,show 5*A/2+5*A/2 = 5*A by ring] at hh
    nlinarith only [hh,ha,mul_le_mul_of_nonneg_right ha hp.le]
  · have hh := mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hp.le (1/50:ℝ))
    rw [← Real.rpow_add hp,show (1/50:ℝ)+49/50 = 1 by norm_num,Real.rpow_one] at hh
    linarith only [hh]

theorem uniform_ranges
    (hj : RawJumpRates W φ m B R) (ht : Board.ConstantTrialRates W φ m B R)
    (hcost : 768*(48*(1024/β^2)) ≤ 1601*Q) (hβ : β ≤ 1/100000000) :
    ∀ᶠ J in atTop, ∃ θ M S K : ℝ, ∃ V ≥ (8:ℝ), ∀ᶠ N in atTop, ∀ {L} (v : Gauge W φ m B L), N ≤ L →
      v.RawWindowAt J R Q θ M S K 1 hβ ∧ Board.ConstantTrialAt W φ m B J R θ M S L V := by
  let θ : ℝ := 1/5000000000
  have hθ : 0 < θ := by unfold θ; norm_num
  have hθ' : θ ≤ 1/5000000000 := le_rfl
  unfold RawJumpRates at hj
  unfold Board.ConstantTrialRates at ht
  filter_upwards [hj,ht,eventually_gt_atTop (4*1601*Q),eventually_gt_atTop (1024:ℝ)]
    with J h₁ h₂ hJ h₀
  obtain ⟨K,_,hw⟩ := walk_windows W φ m B J hβ
  obtain ⟨M,hm,hM⟩ := ((h₂ θ hθ hθ').and (eventually_gt_atTop (0:ℝ))).exists
  obtain ⟨S,hj,ht,hS⟩ := ((h₁ θ hθ hθ').and (hm.and (eventually_gt_atTop (0:ℝ)))).exists
  have hp := Board.paired_grids (W:=W) (φ:=φ) (m:=m) (B:=B) hβ hθ
    (hθ'.trans (by norm_num)) hM hS
  have he := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))
  obtain ⟨V,hV,ht⟩ := ht
  have hgain := (tendsto_rpow_atTop (show (0:ℝ) < 1/50 by norm_num)).eventually
    (eventually_ge_atTop V)
  obtain ⟨L₀,hL⟩ := eventually_atTop.mp (hj.and (ht.and (hp.and (he.and (uniform_window_decay.and hgain)))))
  refine ⟨θ,M,S,K,V,hV,?_⟩
  filter_upwards [hw 1,eventually_ge_atTop L₀] with N h₁ h₂ L v hl
  obtain ⟨hju,htr,hgrid,hlog,⟨hs,hh⟩,hvg⟩ := hL L (h₂.trans hl)
  exact ⟨⟨h₁ v hl,hcost,hJ,h₀,hs,hh,hlog,hju,htr.trial hvg,
    fun ha => hgrid le_rfl (by linarith only [v.pos]) ha⟩,htr⟩

end Gauge
end Critical.Shield.Method.Vary
