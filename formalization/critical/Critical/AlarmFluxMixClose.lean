import Critical.AlarmFluxMixFirst
import Critical.AlarmFluxMixInput

/-! Marginal estimates for the actual unweighted centered mark
suffice for all mixed terms up to the retained time. -/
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
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}

open Mass.Force
variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {step : ∀ n, (v n).Retained} {f z₁ c : ℝ}

def FirstMark (step : ∀ n, (v n).Retained) : Prop :=
  ∀ᶠ n in atTop, ∀ j < (step n).k,
    ∀ x ∈ Ioo ((full (v n)).logRadius j) ((full (v n)).logRadius (j+1)),
    ∀ p l, (∫ z, |defectSlot (v n) j x p l z| ∂supply P) ≤ tiny (length v n)^32

theorem FirstMark.third (h : FirstMark step) (ht : m.Profiles) (hmv : MovingProbes m)
    (hf : 0 < f) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (hc : 0 < c)
    (ho : ∀ n, (v n).p.Origin W φ L B) (hl : Tendsto (length v) atTop atTop)
    (hp : PointEstimates v f z₁ c) : MixedThird step := by
  obtain ⟨H,b,D,γ,N,hH,hb,hD,hγ,hbase⟩ := bundle_bound W φ m ht hmv L B
  let R := 1 + H^3*loss (b/2)^4
  have hr : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hr' : H^3*loss (b/2)^4 ≤ R^4 := (le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ hr (by decide))
  obtain ⟨K,hK,hs⟩ := Base.build (W := W) (φ := φ) (m := m) hγ hD hH hb
    (zero_lt_one.trans_le hr)
  refine of_four ho hl hH hb hK ?_
  filter_upwards [h,hl.eventually_ge_atTop N,ordinary_input hH hb hf hz₁ hu hc ho hl hp]
    with n hi hn hd
  intro j hj x hx
  have hj' := hj.le.trans (step n).prior
  have hx' := Ioo_subset_Icc_self hx
  obtain ⟨d,hL⟩ := hbase (ho n) hn hj' hx'
  refine hs hL d ?_ (mark_input hH hb hr' d.mark (hi j hj x hx))
  intro p l
  have hu₀ := tiny_pos (v n).p.i.length_pos
  exact (hd j hj' x hx' d.ordinary p l).trans (pow_le_pow_left₀ (by positivity)
    (le_mul_of_one_le_left (by positivity) hr) 4)

end Critical.Shield.Alarm.OffBall.Source.Mark

