import Critical.AlarmPriorPeel

/-! The exact marked scalar of T:prefix. The published estimate
for the integrating factor is two-sided, so its lower bound is not
needed here. The variable M denotes the limiting margin 1+x-t. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {x M A : ℝ}

def scalarJ (x M : ℝ) : ℝ := ((1+x)/M) ^ (1/4:ℝ)

theorem scalar_cancel {a : Visit (law P : Measure (Space Ω)) scope}
    (ho : a.p.Origin W φ L B) : scalarJ a.p.x a.site.margin * multiplier a = 1 := by
  have hn := a.p.i.length_pos
  have h := remaining_pos ho le_rfl
  have hp := horizon_pos ho
  have he : (1+a.p.x) / a.site.margin = horizon a / remaining a (Scan.top a 0) := by
    rw [remaining_end,horizon,mul_div_mul_right _ _ hn.ne']
  change ((1+a.p.x) / a.site.margin)^(1/4:ℝ) *
    (remaining a (Scan.top a 0)^(1/4:ℝ) / horizon a^(1/4:ℝ)) = 1
  rw [he, Real.div_rpow hp.le h.le,div_mul_div_comm,mul_comm]
  exact div_self (by positivity)

theorem scalar_limit (ho : ∀ n, (v n).p.Origin W φ L B)
    (h : m.Profiles) (hmv : MovingProbes m)
    (hlen : Tendsto (length v) atTop atTop) (hA : 0 ≤ A) (hb : 0 < B)
    (hs : Boot.Size W φ L B A v)
    (hd : Tendsto (fun n => driftCost (v n)) atTop (𝓝 0))
    (hx : Tendsto (fun n => (v n).p.x) atTop (𝓝 x))
    (hm : Tendsto (margin v) atTop (𝓝 M)) (hp : 0 < M) :
    Tendsto (fun n => zeroMode (v n) 0) atTop (𝓝 (scalarJ x M)) := by
  have hh := hd.add (jump_limit ho hmv hlen)
  rw [add_zero] at hh
  have he : Tendsto (fun n => multiplier (v n) * zeroMode (v n) 0 - initialJ (v n))
      atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (squeeze_zero (fun _ => abs_nonneg _) (fun n => end_control (ho n)) hh)
  have he' := he.add (initialJ_limit h hmv hlen hA hb hs)
  rw [zero_add] at he'
  have hu : Tendsto (fun n => scalarJ (v n).p.x (margin v n)) atTop (𝓝 (scalarJ x M)) :=
    ((hx.const_add 1).div hm hp.ne').rpow_const (Or.inr (by norm_num))
  have hs' := hu.mul he'
  rw [mul_one] at hs'
  refine hs'.congr' (.of_forall fun n => ?_)
  dsimp only [margin]
  rw [sub_add_cancel,← mul_assoc,scalar_cancel (ho n),one_mul]

end Critical.Shield.Alarm.OffBall.Source.Mark