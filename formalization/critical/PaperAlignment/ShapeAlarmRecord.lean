import PaperAlignment.ShapeAlarmBare

/-! Prefix estimates yield all the retained anchors without further data. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Decay
open scoped FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmJointScanRecordN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 152000


open Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {T J f z₁ c M α : ℝ}

def VarySize (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (χ : ℕ → UnitTorusMollifier) (L B H : ℝ)
    (v : ℕ → Visit (law P : Measure (Space Ω)) scope) : Prop :=
  ∀ᶠ n in atTop, ∃ c : ℝ, (v n).p.Born W (χ n) L B c ∧
    (v n).p.i.strength ≤ 2*Real.pi ∧
    |c-1| * (v n).p.i.ε^2 * Real.sqrt (v n).p.i.length ≤ H

theorem vary_size_record (hl : Tendsto (length v) atTop atTop)
    (e : ∀ n, AdmissibleRecord W (χ n) q m L B J (v n).p) :
    VarySize W χ (L+1) B (|J| *(2*Real.pi)^2) v := by
  filter_upwards [hl.eventually_ge_atTop 1] with n hn
  obtain ⟨c,hc,h⟩ := (e n).born
  let i := (v n).p.i
  have hs : i.strength ≤ 2*Real.pi := by
    have hu : ∀ a : Course (Space Ω) m, AdmissibleRecord W (χ n) q m L B J a →
        a.i.strength ≤ 2*Real.pi := by
      intro a ha
      obtain ⟨N,p,_,_,_,_,_,_,_,_,rfl⟩ := ha
      exact p.size.strength
    exact hu _ (e n)
  refine ⟨c,hc,hs,?_⟩
  have ht : 1 ≤ Real.sqrt i.length := Real.one_le_sqrt.mpr hn
  have ht' := zero_lt_one.trans_le ht
  have h₁ : |c-1| * i.ε^2 ≤ |J| *(i.strength/Real.sqrt i.length)^2 :=
    ((lt_div_iff₀ (sq_pos_of_pos i.positive)).mp h).le.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_right h₁ ht'.le).trans ?_
  rw [div_pow,mul_assoc,div_mul_eq_mul_div,mul_comm (i.strength^2),sq (Real.sqrt i.length),
    mul_div_mul_left _ _ ht'.ne']
  exact mul_le_mul_of_nonneg_left ((div_le_self (sq_nonneg _) ht).trans
    (pow_le_pow_left₀ i.coupling_pos.le hs 2)) (abs_nonneg _)

end Critical.Shield.Alarm.OffBall.Source.Boot
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmRecord : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem SegmentPeelControl.retained_anchors (h : SegmentPeelControl W φ ψ q m L B J κ rates e)
    (hb : 0 < B) (d : Family m)
    (hχ : OnSegment χ φ ψ) (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, CappedRecord W q m L B J κ (χ n) (v n).p (v n).j)
    (step : ∀ n, (v n).Retained) : VaryAnchors W χ (L+1) B step := by
  obtain ⟨e',h'⟩ := h.prefix
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨K,hK,hh⟩ := Visit.Retained.Peel.segment_hierarchy W φ ψ m (L+1) B d.profiles d.moving
    e.strength hz (min_le_right _ _) e.rate zero_le_one
  have he (n) := (ha n).1
  obtain ⟨r⟩ := AdmissibleRecord.shape_reference hl he
  refine VaryBareSources.anchors ?_ hχ d.profiles d.moving hl r
  refine ⟨|J| *(2*Real.pi)^2,?_⟩
  filter_upwards [OffBall.Source.Boot.vary_size_record hl he,hl.eventually hh,h.retained hχ hl ha K hK,
    h'.lower hχ hl ha,segment_seed_height (le_refl 3) hb hχ hl he,segment_seed_height (show 3 ≤ 4 by decide) hb hχ hl he]
      with n hc hh hp hh' h₃ h₄
  obtain ⟨c,hc,_,hu⟩ := hc
  obtain ⟨t₀,ht₀,heq⟩ := hχ n
  refine ⟨⟨c,hc,hu⟩,?_⟩
  rw [heq] at hc
  refine hh ht₀ (step n) hc.origin rfl ?_ (h₃ _) (h₄ _) (hh' _)
  intro j hj x hx z hz
  exact hp _ j hj x hx z ⟨hz.1,hz.2.trans (min_le_left _ _)⟩

end Critical.Shield.Method
end
