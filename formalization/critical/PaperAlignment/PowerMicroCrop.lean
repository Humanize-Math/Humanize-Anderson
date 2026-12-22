import PaperAlignment.PowerMicroObserved

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro

open Alarm.OffBall.Source
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable [StandardBorelSpace Ω] [Nonempty Ω]
theorem all_raw_crop (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    {H : ℝ} (hH : 0 ≤ H) (hc : Clipping W φ H B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ χ > 0, ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {x : State} (h : s.Room (-A,x,0)),
      Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R → h.AllCells χ H := by
  obtain ⟨K,hK,hm,hk⟩ := MeanPath.alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  obtain ⟨l,hpeel,hin⟩ := ((uniform_closed W φ m 2 (by norm_num) d hB hT).and
    (all_inward W φ m 2 (by norm_num) d hh hB hδ hu hT)).exists
  filter_upwards [hin] with R hr
  filter_upwards [hr] with J hJ
  obtain ⟨e,he,_⟩ := hpeel J
  obtain ⟨κ,hκ,hp⟩ := crop_seen W φ m he hB d hH hc hT hh hK hk' hm
  obtain ⟨δ,hd,h₀⟩ := micro_raw_crop W φ m B hκ hH
  let χ := min κ (min δ (β/2))
  refine ⟨χ,lt_min hκ (lt_min hd (half_pos q.beta)),?_⟩
  filter_upwards [hJ,hp,h₀] with A ha hcost hsmall s x h hx hf j hj i y E hE
  have hi := ha _ (s.at_length x) (s.valid hx)
  by_cases hb : s.buffer ≤ κ*Real.sqrt (s.grid.t (j+1))
  · have hχ : χ ≤ κ := min_le_left _ _
    have ho := observed_basis (s:=s) (x:=x) (j:=j) hx hi hf hj
    have hv := hcost s (w:=(-A,x,0)) hj ho h (neg_neg A) hb
    refine (hv i y E (rawInfo_mono (Metric.closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right hχ (Real.sqrt_nonneg _))) E hE)).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hχ) s.pos.le)) measureReal_nonneg) le_rfl
  have hχ : χ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hχ' : χ ≤ β/2 := (min_le_right _ _).trans (min_le_right _ _)
  rw [← h.alarmCell_eq]
  refine (hsmall h hx hi hf hj (not_le.mp hb) i y _ (Metric.closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_right hχ (Real.sqrt_nonneg _))) E hE).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hχ') s.pos.le)) measureReal_nonneg) le_rfl

end Critical.Shield.Method.Vary.Gauge.Room
end
