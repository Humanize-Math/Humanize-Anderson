import Critical.AlarmPriorTests
import Critical.AlarmFluxTests
import Critical.JointScanRecord
import Critical.ContactSurveyEstimates

/-! The three branches of the stopped alarm argument use the same
admissible record. Some finite prefixes stay microscopic at every
stamp and are handled directly, without rescaling the earlier times. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

theorem AdmissibleRecord.direct (hl : Tendsto (length v) atTop atTop)
    (e : ∀ n, AdmissibleRecord W φ q m L B J (v n).p) {k : ℕ} (hj : ∀ n, (v n).j ≤ k) :
    Nonempty (Direct.Start W φ (L+1) B v k) := by
  choose c hc h using fun n => (e n).born
  refine ⟨⟨c,hc,hj,?_⟩⟩
  have he : Tendsto (fun n => |J| *(2*Real.pi)^2/length v n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hl.inv_tendsto_atTop.const_mul (|J| *(2*Real.pi)^2)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) he
  let i := (v n).p.i
  have hs : i.strength ≤ 2*Real.pi := by
    have hu : ∀ a : Course (Space Ω) m, AdmissibleRecord W φ q m L B J a →
        a.i.strength ≤ 2*Real.pi := by
      intro a ha
      obtain ⟨N,p,_,_,_,_,_,_,_,_,rfl⟩ := ha
      exact p.size.strength
    exact hu _ (e n)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]
  refine ((lt_div_iff₀ (sq_pos_of_pos i.positive)).mp (h n)).le.trans ?_
  change J*(i.strength/Real.sqrt i.length)^2 ≤ |J| *(2*Real.pi)^2/i.length
  rw [div_pow,Real.sq_sqrt i.length_pos.le,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ i.coupling_pos.le hs 2) (sq_nonneg _) (abs_nonneg _))
    i.length_pos.le

theorem PrefixControl.capped (h : PrefixControl W φ q m L B J rates e)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j) :
    Scan.PointEstimates v e.f (min e.z 1) e.c := by
  intro K hK
  filter_upwards [h.points hl ha K hK] with n hn
  exact fun j hj t ht z hz => hn j hj t ht z ⟨hz.1,hz.2.trans (min_le_left _ _)⟩

def restrictTiming (t : Timing v) {ρ : ℕ → ℕ} (hr : StrictMono ρ) : Timing (v ∘ ρ) :=
  ⟨t.delay,t.positive,t.phase.comp hr.tendsto_atTop,t.steps.comp hr.tendsto_atTop⟩

abbrev CourseRange (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) :=
  fun p : Course (Space Ω) m => p.Origin W φ (L+1) B

def PrefixMean (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (m : Method q.setup) (L B J K : ℝ)
    (rates : Contact.Rates) : Prop :=
  ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)),
    Tendsto (length v) atTop atTop → (∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j) →
    Timing v → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∃ c ∈ Set.Icc (0:ℝ) K,
      Mark.Average (v ∘ ρ) (show (0:ℝ) < 1/4 by norm_num) c

end Critical.Shield.Method

