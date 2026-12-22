import PaperAlignment.ShapeAlarmPair

/-! Control of mixed third moments along a varying sequence of profiles. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxMixFourN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}
local notation "μ" => supply P
variable {V U : Space Ω → UnitTorusOperator} {H b K D A E N : ℝ}

open Mass.Force

theorem vary_of_four {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {step : ∀ n, (v n).Retained}
    (hχ : OnSegment χ φ ψ) (ho : ∀ n, (v n).p.Origin W (χ n) L B) (hl : Tendsto (length v) atTop atTop)
    (hH : 0 ≤ H) (hb : 0 < b) (hK : 0 < K)
    (h : ∀ᶠ n in atTop, ∀ j < (step n).k,
      ∀ x ∈ Ioo ((full (v n)).logRadius j) ((full (v n)).logRadius (j+1)),
        Four W (χ n) (v n) j x H b K) : MixedThird step := by
  obtain ⟨C,hC,hc⟩ := segment_thin_cost W φ ψ m L B hH hb hK
  have ht := (tiny_zero.comp hl).const_mul (2*C)
  rw [mul_zero] at ht
  refine ⟨_,ht,?_⟩
  filter_upwards [h,hl.eventually_ge_atTop 1] with n hn h₁
  dsimp only [Function.comp_def]
  intro j hj x hx
  have hh := hn j hj x hx
  obtain ⟨tₛ,htₛ,heq⟩ := hχ n
  have hor := ho n
  rw [heq] at hor hh
  have hi := hj.le.trans (step n).prior
  have hx' := Ioo_subset_Icc_self hx
  have h₂ := hc htₛ hor h₁ hi hx' (by decide : 514 ≤ 8+510) hh.mark hh.original
  have h₃ := hc htₛ hor h₁ hi hx' (by decide : 514 ≤ 255+263) hh.ordinary hh.mixed
  have hg := (sym_fields (full (v n)) (ho n) hi hx').2
  rw [cubicAt,scaled_cubic _ _ hg,price_smul (Mass.pos _).le]
  have hu := tiny_pos (v n).p.i.length_pos
  refine mul_le_mul_of_nonneg_left ((volumeCost_add_le _ _).trans
    ((add_le_add h₂ h₃).trans (le_add_of_le_of_nonneg ?_ (by positivity)))) (Mass.pos x).le
  unfold length
  ring_nf
  exact le_rfl

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Method Set Mass
open scoped ComplexConjugate ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxMixInputN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance instShapeAlarmAlarmFluxMixInputN2 : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance instShapeAlarmAlarmFluxMixInputN3 : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 960000

section
open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}
local notation "μ" => supply P
variable {V U : Space Ω → UnitTorusOperator} {H b K D A E N : ℝ}


open Mass.Force
variable {f z₁ c : ℝ}

theorem vary_ordinary_input (hH : 0 ≤ H) (hb : 0 < b) (hf : 0 < f) (hz₁ : 0 < z₁)
    (hu : z₁ ≤ 1) (hc : 0 < c) {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
    (hχ : OnSegment χ φ ψ) (ho : ∀ n, (v n).p.Origin W (χ n) L B) (hl : Tendsto (length v) atTop atTop)
    (hp : PointEstimates v f z₁ c) :
    ∀ᶠ n in atTop, ∀ j ≤ (v n).j, ∀ x ∈
      Icc ((full (v n)).logRadius j) ((full (v n)).logRadius (j+1)),
      Deck W (χ n) (v n) j x H b ((full (v n)).field j x) →
      FourthSlot (supply P) ((full (v n)).field j x) x (tiny (length v n)^255) := by
  obtain ⟨K,N₀,hK,hs⟩ := Scan.segment_point_window (L := L) (B := B) W φ ψ m hf hc
  filter_upwards [hl.eventually_ge_atTop N₀,hp K hK,
    hl.eventually (Visit.Retained.log_admissible hf),
    hl.eventually (fourth_estimate hH hb hz₁ (half_pos hc))] with n hn h₀ ht h₁
  intro j hj x hx d
  obtain ⟨tₛ,htₛ,heq⟩ := hχ n
  have hor := ho n
  rw [heq] at hor
  have hh := hs htₛ hor hn (full (v n)) j hj x hx hu (h₀ j hj x hx)
  refine h₁ (Force.eighth x) (Real.exp_pos _) ((full (v n)).measurable_field
    (ho n).regular hj hx) d.field.sym ?_ ?_
  · obtain ⟨F,hF,hg,he⟩ := d.localize
    intro z p q
    change |(raw (Force.eighth x) ∘ (full (v n)).field j x) z (p,q)| ≤ _
    rw [he]
    exact hg.edges _ p q
  intro p t ht'
  exact hh p t ⟨ht.trans ht'.1,ht'.2⟩

end
end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxMixBuildN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}
local notation "μ" => supply P
variable {V U : Space Ω → UnitTorusOperator} {H b K D A E N : ℝ}

open Mass.Force

namespace Base

private theorem combine {t R T K : ℝ} (ht : 0 < t) (hk : T*(R*R) ≤ K) (i j : ℕ) :
    T*(R*t^i * (R*t^j)) ≤ K*t^(i+j) := by
  rw [pow_add, mul_mul_mul_comm R _ R,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hk (by positivity)

theorem vary_build {c R : ℝ} (hc : 0 < c) (hd : 0 ≤ D) (hh : 0 ≤ H) (hb : 0 < b) (hr : 0 < R) :
    ∃ K : ℝ, 0 < K ∧ ∀ {φ : UnitTorusMollifier} {s : Course (Space Ω) m → Prop}
    {v : Visit (law P : Measure (Space Ω)) s} {j : ℕ} {x : ℝ},
      Link (Gaussian.link v.p.a x) (Real.exp x) D c → Base W φ v j x H b →
      FourthSlot (supply P) ((full v).field j x) x (R*tiny v.p.i.length^255) →
      FourthSlot (supply P) (patchField v j x) x (R*tiny v.p.i.length^8) →
      Four W φ v j x H b K := by
  obtain ⟨T,hT,ht⟩ := second_transfer hc hd
  let K := R + 2*T*(R*R)
  have hk : R ≤ K := le_add_of_nonneg_right (by positivity)
  have hu : 2*T*(R*R) ≤ K := le_add_of_nonneg_left hr.le
  have hv : T*(R*R) ≤ K := (mul_le_mul_of_nonneg_right
    (by linarith only [hT] : T ≤ 2*T) (by positivity)).trans hu
  refine ⟨K,hr.trans_le hk,?_⟩
  intro φ s v j x hL d h g
  have hp := tiny_pos v.p.i.length_pos
  have h₁ := d.ordinary.measurable
  have h₂ := d.mark.measurable
  have hf := fun z (p : space) => d.ordinary.size hh hb z p.1 p.2
  have hg := fun z (p : space) => d.mark.size hh hb z p.1 p.2
  have ha : 0 < R*tiny v.p.i.length^255 := by positivity
  have ha' : 0 < R*tiny v.p.i.length^8 := by positivity
  have hw := Real.exp_pos x
  have h₃ := Fourth.second h h₁ hf hw ha
  have h₄ := Fourth.second g h₂ hg hw ha'
  obtain ⟨h₅,h₆⟩ := ht hw ha ha' hL h₁ h₂ hf hg h g
  refine ⟨thin d.ordinary ha.le (mul_le_mul_of_nonneg_right hk (by positivity)) h₃,
    thin d.mark ha'.le (mul_le_mul_of_nonneg_right hk (by positivity)) h₄,
    thin d.original (by positivity) (combine hp hv 255 255) ?_,
    thin d.mixed (by positivity) (combine hp hu 255 8) ?_⟩
  · rw [d.original_eq]
    exact h₅
  rw [d.mixed_eq]
  exact h₆

end Base

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxMixCloseN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}

open Mass.Force
variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {step : ∀ n, (v n).Retained} {f z₁ c : ℝ}


theorem FirstMark.vary_third (h : FirstMark step) (ht : m.Profiles) (hmv : MovingProbes m)
    (hf : 0 < f) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (hc : 0 < c)
    (hχ : OnSegment χ φ ψ) (ho : ∀ n, (v n).p.Origin W (χ n) L B) (hl : Tendsto (length v) atTop atTop)
    (hp : PointEstimates v f z₁ c) : MixedThird step := by
  obtain ⟨H,b,D,γ,N,hH,hb,hD,hγ,hbase⟩ := segment_bundle_bound W φ ψ m ht hmv L B
  let R := 1 + H^3*loss (b/2)^4
  have hr : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hr' : H^3*loss (b/2)^4 ≤ R^4 := (le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ hr (by decide))
  obtain ⟨K,hK,hs⟩ := Base.vary_build (W := W) (m := m) hγ hD hH hb
    (zero_lt_one.trans_le hr)
  refine vary_of_four hχ ho hl hH hb hK ?_
  filter_upwards [h,hl.eventually_ge_atTop N,vary_ordinary_input hH hb hf hz₁ hu hc hχ ho hl hp]
    with n hi hn hd
  intro j hj x hx
  have hj' := hj.le.trans (step n).prior
  have hx' := Ioo_subset_Icc_self hx
  obtain ⟨tₛ,htₛ,heq⟩ := hχ n
  have hor := ho n
  rw [heq] at hor hd ⊢
  obtain ⟨d,hL⟩ := hbase htₛ hor hn hj' hx'
  refine hs hL d ?_ (mark_input hH hb hr' d.mark (hi j hj x hx))
  intro p l
  have hu₀ := tiny_pos (v n).p.i.length_pos
  exact (hd j hj' x hx' d.ordinary p l).trans (pow_le_pow_left₀ (by positivity)
    (le_mul_of_one_le_left (by positivity) hr) 4)

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxMixThirdBoundN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {step : ∀ n, (v n).Retained} {f z₁ c A : ℝ}

theorem vary_first_mark (h : m.Profiles) (hmv : MovingProbes m)
    (hf : 0 < f) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (hc : 0 < c)
    (hχ : OnSegment χ φ ψ) (ho : ∀ n, (v n).p.Origin W (χ n) L B) (hl : Tendsto (length v) atTop atTop)
    (hp : PointEstimates v f z₁ c) (hb : 0 < B) (hA : 0 ≤ A)
    (hs : Boot.VarySize W χ L B A v) : FirstMark step := by
  obtain ⟨S,hS,hunit⟩ := unit_price
  obtain ⟨C₀,A₀,N₀,h₀,ha₀,hstart⟩ := segment_charged_start (L := L) W φ ψ m h hmv hA hb
  obtain ⟨K,C₁,A₁,N₁,hK,h₁,ha₁,hspeed⟩ :=
    segment_charged_slow (L := L) (B := B) W φ ψ m h hz₁ hu hc hf
  obtain ⟨C₂,A₂,d,N₂,h₂,ha₂,hd,hjump⟩ :=
    segment_charged_jump (L := L) (B := B) W φ ψ m h hmv
  obtain ⟨G,N₃,hg,hbase⟩ := segment_coarse_discrepancy W φ ψ m h hmv L B
  obtain ⟨M,hfit⟩ := eventually_atTop.1 (fits q.setup 2)
  have he := all_toll (M := q.setup.loss.K) hS h₀ ha₀ h₁ ha₁ h₂ ha₂ hd hg
  filter_upwards [hl.eventually_ge_atTop 2,hl.eventually_ge_atTop N₀,hl.eventually_ge_atTop N₁,
    hl.eventually_ge_atTop N₂,hl.eventually_ge_atTop N₃,hl.eventually_ge_atTop (2*M),
    hl.eventually he,hp K hK,hs] with n hn hn₀ hn₁ hn₂ hn₃ hn₄ hcost hpoints hseed
  intro j hj y hy p l
  obtain ⟨tₛ,htₛ,heq⟩ := hχ n
  have hor := ho n
  rw [heq] at hor hseed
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
    exact discrepancy_start hor hy' h₃ hu' (hstart htₛ (v := v n) hc hn₀ hu ha)
  · intro i hi x hx hxy
    exact hbase htₛ hor hn₃ (hi.trans hj') hx hxy hy' p l
  · intro i hi x t hs' ht hxt hty
    refine discrepancy_arc r (ho n) (hi.trans hj') hy' h₃ hs' ht hxt hty ?_
    intro u hu'
    have hh := Icc_subset_Icc hs' ht hu'
    exact hspeed htₛ hor hn₁ r i (hi.trans hj') u hh (hpoints i (hi.trans hj') u hh)
  · intro i hi hx
    exact discrepancy_jump r (ho n) (hi.trans_le hj') hy' h₃ hx
      (hjump htₛ r hor hn₂ (hi.trans_le hj'))

theorem vary_mixed_third (h : m.Profiles) (hmv : MovingProbes m)
    (hf : 0 < f) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (hc : 0 < c)
    (hχ : OnSegment χ φ ψ) (ho : ∀ n, (v n).p.Origin W (χ n) L B) (hl : Tendsto (length v) atTop atTop)
    (hp : PointEstimates v f z₁ c) (hb : 0 < B) (hA : 0 ≤ A)
    (hs : Boot.VarySize W χ L B A v) : MixedThird step :=
  (vary_first_mark (step := step) h hmv hf hz₁ hu hc hχ ho hl hp hb hA hs).vary_third
    h hmv hf hz₁ hu hc hχ ho hl hp

end Critical.Shield.Alarm.OffBall.Source.Mark
end
