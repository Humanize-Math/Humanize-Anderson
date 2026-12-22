import PaperAlignment.ShapeAlarmPrefix
import PaperAlignment.ShapeHighHeat
import Critical.RadialUnconditional

/-! A sequence of visits with a variable input profile. The cap and
both tail parameters remain common throughout this sequence. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmVisits : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier}
  {β N K B L J κ : ℝ} {q : Plan β} {m : Method q.setup}
open Alarm Topology TwoLoop.Return.FinitePart Set
open PointCut.Look (OnSegment)
variable {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

def CappedRecord (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (q : Plan β) (m : Method q.setup) (L B J κ : ℝ) (φ : UnitTorusMollifier)
    (a : Course (Space Ω) m) (j : ℕ) : Prop :=
  AdmissibleRecord W φ q m L B J a ∧ priorSafe a P j ∧
    withinCap a P (κ * (coupling a.i.strength a.i.ε)^2) (j+1)

theorem AdmissibleRecord.shape_reference (hl : Tendsto (length v) atTop atTop)
    (e : ∀ n, AdmissibleRecord W (χ n) q m L B J (v n).p) : Nonempty (Reference v) := by
  choose G hG h using fun n => (e n).matrix
  refine ⟨⟨G,hG,?_,fun n => (h n).2.1,fun n => (h n).2.2⟩⟩
  have ht : Tendsto (fun n => 1/Real.sqrt (length v n)) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,Real.sqrt_inv,Real.sqrt_zero,one_div] using hl.inv_tendsto_atTop.sqrt
  change Tendsto (fun n i j => G n i j) atTop (𝓝 fun i j => (1:KineticMatrix) i j)
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => by
    rw [Real.norm_eq_abs]
    exact (h n).1 i j) ht

theorem SegmentPrefixControl.survey (h : SegmentPrefixControl W φ ψ q m L B J κ rates e)
    (hχ : OnSegment χ φ ψ) (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, CappedRecord W q m L B J κ (χ n) (v n).p (v n).j) :
    ∀ K > 0, ∀ᶠ n in atTop, ∀ j ≤ (v n).j, ∀ t ∈ (v n).p.r.arc j,
      LowOrders (v n).p P j t (coupling (v n).p.i.strength (v n).p.i.ε) rates ∧
      NearPoints (v n).p P j t e.f e.z K e.c := by
  intro K hK
  filter_upwards [hl.eventually (h K hK)] with n hn
  intro j hj t ht
  obtain ⟨he,hp,hb⟩ := ha n
  obtain ⟨t₀,hr,heq⟩ := hχ n
  rw [heq] at he
  exact hn hr (v n).p rfl he j (hj.trans (v n).inside.le) t ht
    ⟨fun i hi => hb i (by omega),fun y hy _ => hb j (by omega) y hy,
      (hb j (by omega) t ht).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩
    (fun i hi => hp i (hi.trans_le hj))

theorem SegmentPrefixControl.points (h : SegmentPrefixControl W φ ψ q m L B J κ rates e)
    (hχ : OnSegment χ φ ψ) (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, CappedRecord W q m L B J κ (χ n) (v n).p (v n).j) :
    OffBall.Source.Scan.PointEstimates v e.f e.z e.c := by
  intro K hK
  filter_upwards [h.survey hχ hl ha K hK] with n hn
  intro j hj x hx
  have h₀ : j < (v n).p.r.k := hj.trans_lt (v n).inside
  have he : x ∈ (v n).p.r.arc j := by
    rw [Mesh.arc,Mesh.logPoint,Mesh.logPoint,min_eq_left h₀.le,min_eq_left h₀]
    exact hx
  have hi := (hn j hj x he).2
  rw [NearPoints,track_field _ (ha n).1.origin hj hx] at hi
  exact hi

theorem SegmentPrefixControl.capped (h : SegmentPrefixControl W φ ψ q m L B J κ rates e)
    (hχ : OnSegment χ φ ψ) (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, CappedRecord W q m L B J κ (χ n) (v n).p (v n).j) :
    OffBall.Source.Scan.PointEstimates v e.f (min e.z 1) e.c := by
  intro K hK
  filter_upwards [h.points hχ hl ha K hK] with n hn
  exact fun j hj t ht z hz => hn j hj t ht z ⟨hz.1,hz.2.trans (min_le_left _ _)⟩

theorem SegmentPeelControl.retained (h : SegmentPeelControl W φ ψ q m L B J κ rates e)
    (hχ : OnSegment χ φ ψ) (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, CappedRecord W q m L B J κ (χ n) (v n).p (v n).j) :
    ∀ K > 0, ∀ᶠ n in atTop, ∀ r : (v n).Retained, r.Peel e.f e.z K e.c := by
  intro K hK
  filter_upwards [hl.eventually (h K hK)] with n hn
  intro r j hj x hx
  obtain ⟨he,hp,hb⟩ := ha n
  obtain ⟨t₀,hr,heq⟩ := hχ n
  rw [heq] at he
  have hh := hj.trans r.prior
  have ht := scan_arc hh (retained_arc r hj hx)
  have hc := (hn hr (v n).p rfl he j (hh.trans (v n).inside.le) x ht
    ⟨fun i hi => hb i (by omega),fun y hy _ => hb j (by omega) y hy,
      (hb j (by omega) x ht).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩
    (fun i hi => hp i (hi.trans_le hh))).2
  rw [PeelPoints,retained_field he.origin r hj hx] at hc
  exact hc

theorem SegmentPrefixControl.lower (h : SegmentPrefixControl W φ ψ q m L B J κ rates e)
    (hχ : OnSegment χ φ ψ) (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, CappedRecord W q m L B J κ (χ n) (v n).p (v n).j) :
    ∀ᶠ n in atTop, ∀ r : (v n).Retained, r.Lower := by
  filter_upwards [h.survey hχ hl ha 1 zero_lt_one,hl.eventually (low_quotas rates.L)] with n hn hp
  intro r
  have hc := hp (ha n).1.corridor
  constructor
  · intro j hj x hx
    have hh := (hn j (hj.trans r.prior) x (scan_arc (hj.trans r.prior) (retained_arc r hj hx))).1.first
    rw [retained_field (ha n).1.origin r hj hx] at hh
    rw [cost_first_zero]
    exact hh.trans hc.1
  · intro j hj x hx
    have hh := (hn j (hj.trans r.prior) x (scan_arc (hj.trans r.prior) (retained_arc r hj hx))).1.pair
    rw [retained_field (ha n).1.origin r hj hx] at hh
    rw [pair_cost_zero,← mul_div_assoc]
    exact hh.trans (div_le_div_of_nonneg_right hc.2 (by norm_num))

open Contact.HeatBudget
variable {b : Visit (law P : Measure (Space Ω)) scope}

theorem SegmentPrefixControl.vanishing (h : SegmentPrefixControl W φ ψ q m L B J κ rates e)
    (hχ : OnSegment χ φ ψ) (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, CappedRecord W q m L B J κ (χ n) (v n).p (v n).j)
    (hmv : MovingProbes m) (d : RareWeightedProbeFamily) {α : ℝ} (hα : 0 < α) (h₁ : 1/8 ≤ α) :
    OffBall.Source.Scan.Vanishing v d hα := by
  filter_upwards with j
  intro R Q i k
  let f := d.asLp R i
  let g := d.asLp Q k
  let C := Real.exp (2*j)
  have he : Tendsto (fun n => C*(tiny (length v n)^496/2)*‖g‖*‖f‖) atTop (𝓝 0) := by
    simpa only [zero_pow (show (496:ℕ) ≠ 0 by decide),zero_div,mul_zero,zero_mul,Function.comp_def]
      using (((((tiny_zero.comp hl).pow 496).div_const 2).const_mul C).mul_const ‖g‖).mul_const ‖f‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [h.survey hχ hl ha 1 zero_lt_one,hl.eventually (low_quotas rates.L)] with n hn hq
  have hj : (v n).j-j ≤ (v n).j := Nat.sub_le _ _
  have hx := scan_arc hj (x := top (v n) j)
    (right_mem_Icc.mpr ((full (v n)).ordered _ hj))
  have hs := (hn _ hj _ hx).1.first
  have ho := (ha n).1.origin
  rw [stamp_field ho j,top_time] at hs
  have hh := hs.trans (hq (ha n).1.corridor).1
  rw [show (7:ℕ) = 4*1+3 from rfl,quota_eq (v n).p.i.length_pos] at hh
  rw [sub_zero,Real.norm_eq_abs]
  exact (stamp_mean ho hmv j hα h₁ f g).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le) (norm_nonneg _))
    (norm_nonneg _))

end Critical.Shield.Method
end
