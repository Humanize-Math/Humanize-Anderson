import Critical.ContactSurveyReading

/-! For every fixed depth the uncentered readings of the ordinary
probes have vanishing expectation, including on microscopic paths. -/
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

open Contact.HeatBudget
variable {b : Visit (law P : Measure (Space Ω)) scope}

theorem PrefixControl.vanishing (h : PrefixControl W φ q m L B J rates e)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j)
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
  filter_upwards [h.survey hl ha 1 zero_lt_one,hl.eventually (low_quotas rates.L)] with n hn hq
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
