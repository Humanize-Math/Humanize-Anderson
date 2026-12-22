import Critical.ContactSurveyRetained

/-! The retained low-order costs follow from the contact estimates
with no additional hypothesis on the selected sequence. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

theorem PrefixControl.lower (h : PrefixControl W φ q m L B J rates e)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j) :
    ∀ᶠ n in atTop, ∀ r : (v n).Retained, r.Lower := by
  filter_upwards [h.survey hl ha 1 zero_lt_one,hl.eventually (low_quotas rates.L)] with n hn hp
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

end Critical.Shield.Method
