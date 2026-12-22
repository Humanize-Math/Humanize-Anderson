import PaperAlignment.ShapeAlarmTestPath

/-! Measured marks on both initial and retained visits for varying profiles. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxPaidN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ ψ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}

  {T C f z₁ c : ℝ}


theorem vary_paid (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1)
    (ha : 0 < c) (hf : 0 < f) (htest : 0 ≤ T) (hC : 1 ≤ C) (M : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {χ : ℕ → UnitTorusMollifier}, OnSegment χ φ ψ → ∀ {s : Course (Space Ω) m → Prop}
      {v : ℕ → Visit (law P : Measure (Space Ω)) s}, (∀ n, (v n).p.Origin W (χ n) L B) →
      Tendsto (length v) atTop atTop → PointEstimates v f z₁ c → ∀ (a : ∀ n, Scan.Base (v n))
      (j : ℕ) (Y : ℕ → Space Ω → ℝ),
      (∀ᶠ n in atTop, (a n).p ≤ (v n).j-j ∧ Entry (a n) T C ∧
        ∃ d : Scan.Probe (v n).radius T, Scan.top (v n) j ≤ d.stop ∧
          ∀ t : ℝ, (supply P).real {z | t < |Y n z|} =
            (supply P).real {z | t < |reading (full (v n)) d ((v n).j-j) (Scan.top (v n) j) z|}) →
      Paid v M Y (fun n => D*(v n).relative j ^ 2*(1+|Real.log ((v n).relative j)|)^4) := by
  let J := |Alarm.rate M|+1
  have hJ : 0 < J := by unfold J; positivity
  obtain ⟨K,U,N₀,hK,hU,hp⟩ := Mark.segment_tested_path W φ ψ m h hl hb hz₁ hu ha hf htest
    (show (1:ℝ) ≤ 20 by norm_num) (show 0 ≤ J+1 by positivity)
  obtain ⟨V,hV,hbase⟩ := base_price P hC (show 0 ≤ J+1 by positivity)
  let D := U+V
  refine ⟨D,add_pos hU hV,?_⟩
  intro χ hχ s v ho hlen he a j Y hy
  refine ⟨fun n => Scan.error D (length v n),(Scan.error_limit D).comp hlen,J,
    by unfold J; linarith only [le_abs_self (Alarm.rate M)],?_⟩
  filter_upwards [hy,hlen.eventually (eventually_ge_atTop N₀),hlen.eventually hbase,
    hlen.eventually (eventually_ge_atTop (1:ℝ)),point_segments he a j hK] with n hn hN hh h₁ hs
  obtain ⟨hstart,he₀,d,hstop,heq⟩ := hn
  have hr : (v n).relative j ≤ 1 := by
    rw [← top_scale]
    exact (div_le_one (v n).radius_pos).mpr (top_le _)
  let u := (a n).segment j hstart
  obtain ⟨tₛ,htₛ,heqξ⟩ := hχ n
  have hor := ho n
  rw [heqξ] at hor
  have hc := hp htₛ hor hN (full (v n)) d u hstop hs (top_scale j).le hr
  have hx := hh (a n).inside.1 ((Real.exp_le_exp.mpr u.ordered).trans u.radius) (a n).depth
    ((div_le_div_of_nonneg_right (Real.exp_le_exp.mpr u.ordered) (v n).radius_pos.le).trans (top_scale j).le)
    hr (Classical.choice (he₀ d (u.ordered.trans hstop)))
  have hz := (measureReal_union_le _ _).trans (add_le_add hc hx)
  have hsum : (supply P).real {z | D*envelope (length v n) ((v n).relative j) 8 < |Y n z|} ≤
      Real.exp (-(J*length v n)) := by
    rw [heq]
    refine (measureReal_mono ?_).trans (hz.trans ?_)
    · intro z ht
      by_contra ht'
      obtain ⟨h₁,h₂⟩ := not_or.mp (show ¬ (_ ∨ _) from ht')
      simp only [Set.mem_setOf_eq] at h₁ h₂ ht
      rw [show D = U+V from rfl,add_mul] at ht
      apply not_lt_of_ge _ ht
      refine le_trans ?_ (add_le_add (le_of_not_gt h₁) (le_of_not_gt h₂))
      exact (le_of_eq (congrArg abs (sub_add_cancel _ _).symm)).trans (abs_add_le _ _)
    · rw [← two_mul,show -(J*length v n) = length v n + -((J+1)*length v n) by ring,Real.exp_add]
      exact mul_le_mul_of_nonneg_right ((by linarith : 2 ≤ length v n + 1).trans
        (Real.add_one_le_exp _)) (Real.exp_nonneg _)
  rw [← ofReal_measureReal (μ := (law P : Measure (Space Ω))) (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  rw [neg_mul]
  have hid (s r : ℝ) : D*envelope s r 8 = D*r^2*(1+|Real.log r|)^4+Scan.error D s := by
    unfold envelope Scan.error
    ring
  rw [hid] at hsum
  simpa only [Real.norm_eq_abs] using hsum

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxCenteredN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


variable {T C f z₁ c M α : ℝ}

theorem vary_centered (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hχ : OnSegment χ φ ψ) (hor : ∀ n, (v n).p.Origin W (χ n) L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < c) (hf : 0 < f)
    (hp : PointEstimates v f z₁ c) (M : ℝ) (hα : 0 < α) (h₁ : 1/8 ≤ α) (h₂ : α ≤ 1)
    (a : ∀ n, Scan.Base (v n)) (hstart : ∀ j, ∀ᶠ n in atTop, (a n).p ≤ (v n).j-j)
    (hw : Available v a) :
    ∃ D : ℝ, 0 < D ∧ ∀ (j : ℕ) (k : RareWeakPDETest),
      Paid v M (fun n => centeredKernelStatistic (supply P) ((v n).markedAt j hα k.asLp))
        (fun n => cost D ((v n).relative j) k) := by
  obtain ⟨T,hT,ht⟩ := Scan.weighted (m := m) (P := P) hα h₁ h₂
  obtain ⟨C,hC,hc⟩ := hw T (zero_le_one.trans hT)
  obtain ⟨D,hD,hh⟩ := Mark.vary_paid W φ ψ m h hl hb hz₁ hu ha hf (zero_le_one.trans hT) hC M
  refine ⟨D,hD,?_⟩
  intro j k
  let e := endpoint k
  let A := unitSize k
  let Y n := centeredKernelStatistic (supply P) ((v n).markedAt j hα k.asLp)
  have hn : 0 ≤ A := mul_self_nonneg _
  change Paid v M Y (fun n => D*(v n).relative j ^ 2*(1+|Real.log ((v n).relative j)|)^4*A)
  rcases hn.eq_or_lt with he|ha'
  · have hh := zero_test k he.symm
    refine ⟨fun _ => 0,tendsto_const_nhds,Alarm.rate M+1,by linarith,?_⟩
    filter_upwards with n
    have hz (z) : Y n z = 0 := by
      simp [Y,centeredKernelStatistic,hh,Visit.markedAt]
    simp [← he,hz]
  have hprice : Paid v M (fun n z => A⁻¹*Y n z)
      (fun n => D*(v n).relative j ^ 2*(1+|Real.log ((v n).relative j)|)^4) := by
    refine hh hχ hor hlen hp a j _ ?_
    have hper := Visit.period hlen (fun n => (hor n).high)
    filter_upwards [hstart j,hc,
      eventually_compactSupport_subset_rareCenteredOpenCell hper e.compact] with n hj hs he
    obtain ⟨d,hstop,hd⟩ := ht (v n) j e e he he ha'
    refine ⟨hj,hs,d,hstop.ge,?_⟩
    exact measured hα (hor n) hmv j e he d hd
  obtain ⟨u,hu,J,hJ,hpaid⟩ := hprice
  refine ⟨fun n => u n*A,by simpa only [zero_mul] using hu.mul_const A,J,hJ,?_⟩
  filter_upwards [hpaid] with n hn
  refine (measure_mono ?_).trans hn
  intro z hz
  change _ < ‖A⁻¹*Y n z‖
  rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr ha'.le),← div_eq_inv_mul,lt_div_iff₀ ha',add_mul]
  exact hz

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxLimitsN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


variable {f z₁ c M α D u J : ℝ}


theorem vary_marks (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hχ : OnSegment χ φ ψ) (hor : ∀ n, (v n).p.Origin W (χ n) L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < c) (hf : 0 < f)
    (hp : PointEstimates v f z₁ c) (M : ℝ) (hα : 0 < α) (h₁ : 1/8 ≤ α) (h₂ : α ≤ 1)
    (a : ∀ n, Scan.Base (v n)) (hstart : ∀ j, ∀ᶠ n in atTop, (a n).p ≤ (v n).j-j)
    (hw : Available v a) (t : Timing v) (hm : Average v hα u) (hu' : 0 ≤ u) (hu'' : u ≤ J) :
    Nonempty (Marks v M J) := by
  obtain ⟨D,_,hh⟩ := vary_centered h hl hb hχ hor hlen hmv hz₁ hu ha hf hp M hα h₁ h₂ a hstart hw
  obtain ⟨d⟩ := Direct.exists_list
  exact ⟨⟨d,α,hα,u,hu',hu'',fun i => tests t hα hm hh (d.probe i)⟩⟩

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxTestsN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


variable {f z₁ c M α D u J A : ℝ}

theorem vary_cut_marks (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hχ : OnSegment χ φ ψ) (hor : ∀ n, (v n).p.Origin W (χ n) L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < c) (hf : 0 < f)
    (hp : PointEstimates v f z₁ c) (M : ℝ) (hα : 0 < α) (h₁ : 1/8 ≤ α) (h₂ : α ≤ 1)
    (step : ∀ n, (v n).Retained) (t : Timing v) (hm : Average v hα u) (hu' : 0 ≤ u) (hu'' : u ≤ J) :
    Nonempty (Marks v M J) := by
  refine vary_marks h hl hb hχ hor hlen hmv hz₁ hu ha hf hp M hα h₁ h₂
    (fun n => Base.grain (step n)) (grain_before step hlen t) ?_ t hm hu' hu''
  intro T hT
  obtain ⟨C,N,hC,hc⟩ := Mark.segment_coarse W φ ψ m h hl hb hT
  refine ⟨C,hC,?_⟩
  filter_upwards [hlen.eventually_ge_atTop N] with n hn
  obtain ⟨tₛ,htₛ,heq⟩ := hχ n
  have hor' := hor n
  rw [heq] at hor'
  exact hc htₛ hor' hn (step n)

theorem vary_raw_marks (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hχ : OnSegment χ φ ψ) (hor : ∀ n, (v n).p.Origin W (χ n) L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < c) (hf : 0 < f)
    (hp : PointEstimates v f z₁ c) (M : ℝ) (hα : 0 < α) (h₁ : 1/8 ≤ α) (h₂ : α ≤ 1)
    (hA : 0 ≤ A) (hs : Boot.VarySize W χ L B A v)
    (step : ∀ n, (v n).site.microscopic) (t : Timing v)
    (hm : Average v hα u) (hu' : 0 ≤ u) (hu'' : u ≤ J) :
    Nonempty (Marks v M J) := by
  refine vary_marks h hl hb hχ hor hlen hmv hz₁ hu ha hf hp M hα h₁ h₂
    (fun n => Base.micro (step n)) (fun _ => .of_forall fun _ => Nat.zero_le _) ?_ t hm hu' hu''
  intro T hT
  obtain ⟨C,N,hC,hc⟩ := Mark.segment_fine W φ ψ m h hl hb hA hT
  refine ⟨C,hC,?_⟩
  filter_upwards [hlen.eventually_ge_atTop N,hs] with n hn he
  obtain ⟨_,h₀,h₁,h₂⟩ := he
  obtain ⟨tₛ,htₛ,heq⟩ := hχ n
  rw [heq] at h₀
  exact hc htₛ h₀ hn h₁ h₂ (step n)

end Critical.Shield.Alarm.OffBall.Source.Mark
end
