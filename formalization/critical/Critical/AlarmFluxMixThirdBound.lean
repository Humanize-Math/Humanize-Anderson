import Critical.AlarmFluxMixBaseline
import Critical.AlarmFluxMixTelescope
import Critical.AlarmFluxMixEarly
import Critical.AlarmFluxMixSpeed
import Critical.AlarmFluxMixToll

/-! No moment assumption on the marked kernel is needed. Earlier
spatial decorrelation supplies a baseline for the last log N units
of the comparison. Previous insertions are paid using their alarms. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance mixThirdBoundInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {step : ∀ n, (v n).Retained} {f z₁ c A : ℝ}

theorem first_mark (h : m.Profiles) (hmv : MovingProbes m)
    (hf : 0 < f) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (hc : 0 < c)
    (ho : ∀ n, (v n).p.Origin W φ L B) (hl : Tendsto (length v) atTop atTop)
    (hp : PointEstimates v f z₁ c) (hb : 0 < B) (hA : 0 ≤ A)
    (hs : Boot.Size W φ L B A v) : FirstMark step := by
  obtain ⟨S,hS,hunit⟩ := unit_price
  obtain ⟨C₀,A₀,N₀,h₀,ha₀,hstart⟩ := charged_start (L := L) W φ m h hmv hA hb
  obtain ⟨K,C₁,A₁,N₁,hK,h₁,ha₁,hspeed⟩ :=
    charged_slow (L := L) (B := B) W φ m h hz₁ hu hc hf
  obtain ⟨C₂,A₂,d,N₂,h₂,ha₂,hd,hjump⟩ :=
    charged_jump (L := L) (B := B) W φ m h hmv
  obtain ⟨G,N₃,hg,hbase⟩ := coarse_discrepancy W φ m h hmv L B
  obtain ⟨M,hfit⟩ := eventually_atTop.1 (fits q.setup 2)
  have he := all_toll (M := q.setup.loss.K) hS h₀ ha₀ h₁ ha₁ h₂ ha₂ hd hg
  filter_upwards [hl.eventually_ge_atTop 2,hl.eventually_ge_atTop N₀,hl.eventually_ge_atTop N₁,
    hl.eventually_ge_atTop N₂,hl.eventually_ge_atTop N₃,hl.eventually_ge_atTop (2*M),
    hl.eventually he,hp K hK,hs] with n hn hn₀ hn₁ hn₂ hn₃ hn₄ hcost hpoints hseed
  intro j hj y hy p l
  let r := full (v n)
  have hj' := hj.le.trans (step n).prior
  have hj₀ := hj'.trans_lt (v n).inside
  have hj₁ : (j:ℝ) ≤ q.setup.loss.K*length v n :=
    (Nat.cast_le.mpr hj₀.le).trans ((v n).p.r.count.trans
      (mul_le_mul_of_nonneg_left (ho n).start.low q.setup.loss.pos.le))
  have hN : M ≤ (v n).p.N := by
    change 2*M ≤ (v n).p.i.length at hn₄
    linarith only [hn₄,(ho n).high]
  have hw := (r.interval (Ioo_subset_Icc_self hy)).2
  have hπ := (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hw)
    (by norm_num : (0:ℝ) ≤ 2)).trans
      ((hfit (v n).p.N hN (v n).p.i (ho n).start.low).patch (v n).p.r _ hj₀)
  have hy' : Real.exp y ≤ 1/2 := by linarith only [hπ]
  have h₃ := hunit hy' p l
  have hbill := billJ_nonneg (by linarith only [hn] : 1 ≤ length v n)
  rw [← discrepancy_final]
  refine le_trans (moving_baseline r.logRadius (discrepancy r y p l) hn
    ?_ ?_ ?_ hg (Ioo_subset_Icc_self hy) (fun i hi => r.ordered i (hi.trans hj')) ?_ ?_ ?_ ?_)
    (hcost j hj₁)
  · unfold toll; positivity
  · unfold toll; positivity
  · unfold toll; positivity
  · obtain ⟨c,hc,hu,ha⟩ := hseed
    have hu' : Boot.start (v n) ≤ y :=
      (Scan.log_order r (Nat.zero_le _) (Nat.le_succ_of_le hj')).trans hy.1.le
    exact discrepancy_start (ho n) hy' h₃ hu' (hstart (v := v n) hc hn₀ hu ha)
  · intro i hi x hx hxy
    exact hbase (ho n) hn₃ (hi.trans hj') hx hxy hy' p l
  · intro i hi x t hs' ht hxt hty
    refine discrepancy_arc r (ho n) (hi.trans hj') hy' h₃ hs' ht hxt hty ?_
    intro u hu'
    have hh := Icc_subset_Icc hs' ht hu'
    exact hspeed (ho n) hn₁ r i (hi.trans hj') u hh (hpoints i (hi.trans hj') u hh)
  · intro i hi hx
    exact discrepancy_jump r (ho n) (hi.trans_le hj') hy' h₃ hx
      (hjump r (ho n) hn₂ (hi.trans_le hj'))

theorem mixed_third (h : m.Profiles) (hmv : MovingProbes m)
    (hf : 0 < f) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (hc : 0 < c)
    (ho : ∀ n, (v n).p.Origin W φ L B) (hl : Tendsto (length v) atTop atTop)
    (hp : PointEstimates v f z₁ c) (hb : 0 < B) (hA : 0 ≤ A)
    (hs : Boot.Size W φ L B A v) : MixedThird step :=
  (first_mark (step := step) h hmv hf hz₁ hu hc ho hl hp hb hA hs).third
    h hmv hf hz₁ hu hc ho hl hp

end Critical.Shield.Alarm.OffBall.Source.Mark

