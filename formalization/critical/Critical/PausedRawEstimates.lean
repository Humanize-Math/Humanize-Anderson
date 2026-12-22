import Critical.PausedRawRuns
import Critical.SlotRawEstimates
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance pausedRawInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

open Alarm.Selection

variable [StandardBorelSpace Ω] [Nonempty Ω]



def SignalRule : Prop :=
  ∀ {β : ℝ} {q : Seed.Plan β} (m : Method q.setup) (B : ℝ),
    CommonDecision W φ m B

def PausedRawEstimates {α b β : ℝ} (p : Parameters α b β) (γ κ : ℝ) : Prop :=
  ∀ᶠ B in atTop, ∃ l : Alarm.Direct.List, ∃ᶠ n in atTop,
    PausedRawRuns φ W p.readout (p.heatSeed φ W B) (p.heatCandidate φ W B l n) B γ κ (p.weightBound φ) p.tiny

def PausedRawMotionFamily : Prop :=
  ∃ α b γ, 10*α ≤ Critical.Budget.tau Critical.Budget.a ∧ γ ≤ (1:ℝ)/1000 ∧
    ∃ κ > 0, 400000*κ ≤ γ ∧ ∃ᶠ β in 𝓝[>] (0:ℝ),
      ∃ p : Parameters α b β, PausedRawEstimates φ W p γ κ

variable {φ W}


theorem PausedRawEstimates.slot (hjets : SignalRule φ W) {α b β γ κ : ℝ}
    {p : Parameters α b β} (h : PausedRawEstimates φ W p γ κ)
    (hT : TalentiSharpSobolev4) :
    SlotRawEstimates φ W p γ κ := by
  obtain ⟨H,hH,hprice⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (eventually_ge_atTop (p.completeCost φ))).exists
  have hh : ∀ᶠ B in atTop, Alarm.OffBall.Clipping W φ H (B/2) :=
    ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually
      (Alarm.OffBall.clipping W φ hH)
  let t := Gauge.Board.plateDepth
    (Gauge.Board.frozenExponent p.referencePlan (p.base φ).H (p.weightBound φ))
  have ht : 0 ≤ 64 * t.val := mul_nonneg (by norm_num) (le_trans zero_le_one t.2)
  filter_upwards [h,hh,Alarm.OffBall.clipping W φ ht,
    Alarm.OffBall.clipping W φ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hH),
    Alarm.OffBall.clipping W φ (by norm_num : (0:ℝ) ≤ 64),
    seed_range (β:=β) φ (Seed.copy W 0) (by norm_num : (0:ℝ) ≤ 2),
    eventually_gt_atTop (0:ℝ)] with B hB hhalf hslot hwide h₁ h₂ hpos
  obtain ⟨l,hl⟩ := hB
  refine ⟨l,(hl.and_eventually (calibrated_heat φ W p hT hprice hpos l)).mono ?_⟩
  rintro n ⟨hr,hc,_⟩
  refine hr.slot hc hwide h₁ hhalf ?_ (hjets _ _)
    (p.heatCandidate_slot φ W B l n) (p.heatCandidate_localized φ W B l n) hpos hT h₂
  rw [p.heatCandidate_exponent φ W B l n]
  exact hslot

theorem PausedRawMotionFamily.slot (h : PausedRawMotionFamily φ W) (hjets : SignalRule φ W)
    (hT : TalentiSharpSobolev4) : SlotRawMotionFamily φ W := by
  obtain ⟨α,b,γ,hα,hu,κ,hk,hk',hh⟩ := h
  refine ⟨α,b,γ,hα,hu,κ,hk,hk',hh.mono ?_⟩
  rintro β ⟨p,hp⟩
  exact ⟨p,hp.slot hjets hT⟩

theorem SignalRule.decision (h : SignalRule φ W) : DecisionRule φ W :=
  fun m B => (h m B).1

end Critical.Trajectory.Chart

