import Critical.AlarmFluxMeanNearby
import Critical.AlarmFluxMeanSlow

/-! Any fixed number of adjacent marks have the same asymptotic
constant mode. This statement does not require the number of earlier
insertions to be bounded. -/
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
  {j : ℕ} {x : ℝ}

variable {a z₁ f c : ℝ}

theorem point_oscillation (h : m.Profiles) (hmv : MovingProbes m)
    (hor : ∀ n, (v n).p.Origin W φ L B) (hlen : Tendsto (length v) atTop atTop)
    (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < a) (hf : 0 < f)
    (hp : PointEstimates v f z₁ a) (d : ℕ) :
    Tendsto (fun n => zeroMode (v n) d - zeroMode (v n) 0) atTop (𝓝 0) := by
  obtain ⟨K,C,N,hK,hC,hc⟩ := Mark.slow (L := L) (B := B) W φ m h hz₁ hu ha hf
  obtain ⟨D,M,hD,hd⟩ := jump_slow q
  let A := max C D
  have he := (billJ_small.comp hlen).const_mul A
  have hh := (he.add he).const_mul (d:ℝ)
  rw [mul_zero,add_zero,mul_zero] at hh
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ hh
  filter_upwards [hlen.eventually_ge_atTop N,hlen.eventually_ge_atTop M,
    hlen.eventually_ge_atTop 1,hp _ hK] with n hn hm ht hh
  have hb := billJ_nonneg ht
  have h₀ : 0 ≤ A := hC.trans (le_max_left _ _)
  apply previous (mul_nonneg h₀ hb)
  · intro j hj r
    refine meanJ_arc r (hor n) hj (mul_nonneg h₀ hb) ?_
    intro x hx
    exact (hc (hor n) hn r j hj x hx (hh j hj x hx)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hb)
  · intro j hj r
    exact (hd r (hor n) hmv hm hj).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hb)

theorem from_zeroMode (h : m.Profiles) (hmv : MovingProbes m)
    (hor : ∀ n, (v n).p.Origin W φ L B) (hlen : Tendsto (length v) atTop atTop)
    (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < a) (hf : 0 < f)
    (hp : PointEstimates v f z₁ a) (t : Timing v)
    (hz : Tendsto (fun n => zeroMode (v n) 0) atTop (𝓝 c)) :
    Average v (show (0:ℝ) < 1/4 by norm_num) c := by
  refine Mark.profile h hmv hor hlen t ?_
  refine tendsto_rareIteratedLimit_of_fixed_limits (b := fun _ => c) ?_ tendsto_const_nhds
  intro d
  have hh := (point_oscillation h hmv hor hlen hz₁ hu ha hf hp (d+1)).add hz
  simpa only [sub_add_cancel,zero_add] using hh

end Critical.Shield.Alarm.OffBall.Source.Mark
