import Critical.ScoreMode
import Critical.ScoreInterleave
import Critical.ContactSurveyQuota

/-! Enlarge the fixed mass interval before applying the common
tail estimates. After the interval is fixed, the normalized initial
counterterm on that row can be made smaller than one. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget
variable {L T α : ℝ} {rates : Contact.Rates} {e : TailRange}

variable {D₀ : ℝ} {hb : 0 ≤ D₀} {d : Direct.List} {i : ℕ}


variable {a : Course (Space Ω) m}
   {v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)}
   {r : Contact.Rates} {j : ℕ}

theorem stretch (h : ObservedRecord W φ q m L B J rates a j) (r : Contact.Rates) :
    ObservedRecord W φ q m L B (max (max J 1) (rates.height φ β J)) r a j := by
  let A := max (max J 1) (rates.height φ β J)
  have he : J ≤ A := le_trans (le_max_left _ _) (le_max_left _ _)
  have h₀ : 0 ≤ A := zero_le_one.trans (le_trans (le_max_right _ _) (le_max_left _ _))
  have hz : rates.height φ β J ≤ r.height φ β A := by
    refine le_trans (show rates.height φ β J ≤ A from le_max_right _ _) ?_
    unfold Contact.Rates.height
    apply le_max_of_le_left
    have := q.setup.beta
    linarith only [div_nonneg (add_nonneg (sq_nonneg φ.exists_initialNoiseTest_scale.choose) h₀) this.le]
  refine ⟨?_,h.2.1,?_⟩
  · obtain ⟨N,p,r',hn,hh,hd,hβ,hc,hx,hG,ha⟩ := h.1
    exact ⟨N,p,r',hn,hh,hd,hβ,hc.trans_le
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he (sq_nonneg _))
        (sq_nonneg _)),hx,hG,ha⟩
  · intro l hl x hx
    exact (h.2.2 l hl x hx).trans_le (mul_le_mul_of_nonneg_right hz (sq_nonneg _))

def Initial (b : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)) :=
  ∃ c : ℝ, b.p.Born W φ (L+1) B c ∧ b.p.i.strength ≤ 2*Real.pi ∧
    |c-1| * b.p.i.ε^2 * Real.sqrt b.p.i.length ≤ 1

theorem initial_small (hl : Tendsto (length v) atTop atTop)
    (e : ∀ n, AdmissibleRecord W φ q m L B J (v n).p) :
    ∀ᶠ n in atTop, Initial (v n) := by
  have ht : Tendsto (fun n => Real.sqrt (length v n)) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [hl.eventually_ge_atTop (k^2)] with n hn
    exact Real.le_sqrt_of_sq_le hn
  filter_upwards [ht.eventually_ge_atTop (|J| *(2*Real.pi)^2)] with n hn
  obtain ⟨c,hc,h⟩ := (e n).born
  let i := (v n).p.i
  have hs : i.strength ≤ 2*Real.pi := (e n).corridor.strength
  refine ⟨c,hc,hs,?_⟩
  have ht' := Real.sqrt_pos.mpr i.length_pos
  have h₁ : |c-1| * i.ε^2 ≤ |J| *(i.strength/Real.sqrt i.length)^2 :=
    ((lt_div_iff₀ (sq_pos_of_pos i.positive)).mp h).le.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_right h₁ ht'.le).trans ?_
  rw [div_pow,mul_assoc,div_mul_eq_mul_div,mul_comm (i.strength^2),sq (Real.sqrt i.length),
    mul_div_mul_left _ _ ht'.ne',← mul_div_assoc,div_le_one ht']
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ i.coupling_pos.le hs 2)
    (abs_nonneg _)).trans hn

def Tiny (b : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)) : Prop :=
  ∀ j, b.stamp j * (∫ z, ‖tensor (I := Fin 1) (supply P) (b.effAt j) (Scan.top b j) z‖) ≤
    tiny b.p.i.length^496 / 2

theorem first_small (h : PrefixControl W φ q m L B J rates e)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j) :
    ∀ᶠ n in atTop, Tiny (v n) := by
  filter_upwards [h.survey hl ha 1 zero_lt_one,hl.eventually (low_quotas rates.L)] with n hn hq
  intro j
  have hj : (v n).j-j ≤ (v n).j := Nat.sub_le _ _
  have hx := scan_arc hj (x := Scan.top (v n) j)
    (right_mem_Icc.mpr ((full (v n)).ordered _ hj))
  have hs := (hn _ hj _ hx).1.first
  rw [stamp_field (v n).allowed j,top_time] at hs
  have hh := hs.trans (hq (ha n).1.corridor).1
  rw [show (7:ℕ) = 4*1+3 from rfl,quota_eq (v n).p.i.length_pos] at hh
  exact hh

end Critical.Shield.Alarm.Selection

