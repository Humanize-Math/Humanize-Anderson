import Critical.AlarmOffScope

/-! A microscopic cutoff and a mesh need not have identical logarithmic
length. The clock uses the actual cutoff length throughout. Both bounds
relating the two lengths are part of the physical starting data. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance alarmWideRecordInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}
  {a : Course (Space Ω) m} {H M : ℝ}
open Alarm.Mass Alarm.Mass.Force Set OffBall.Source.Scan

structure WideRecord (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (a : Course (Space Ω) m) : Prop where
  corridor : Record.Corridor a.i.length a.i
  born : ∃ c, a.Born W φ (L+1) B c ∧
    |c-1| < J*(coupling a.i.strength a.i.ε)^2/a.i.ε^2
  matrix : ∃ (G : KineticMatrix) (hG : matrixCube G (1/8)), matrixCube G (1/Real.sqrt a.i.length) ∧
    a.a = matrixHeat G hG ∧ a.x = a.i.y*Real.sqrt G.det/a.i.length - 1

theorem AdmissibleRecord.wide (r : AdmissibleRecord W φ q m L B J a) :
    WideRecord W φ m L B J a := ⟨r.corridor,r.born,r.matrix⟩

namespace WideRecord

theorem origin (r : WideRecord W φ m L B J a) : a.Origin W φ (L+1) B :=
  r.born.choose_spec.1.origin

theorem direct (hl : Tendsto (length v) atTop atTop)
    (e : ∀ n, WideRecord W φ m L B J (v n).p) {k : ℕ} (hj : ∀ n, (v n).j ≤ k) :
    Nonempty (Direct.Start W φ (L+1) B v k) := by
  choose c hc h using fun n => (e n).born
  refine ⟨⟨c,hc,hj,?_⟩⟩
  have he : Tendsto (fun n => |J| *(2*Real.pi)^2/length v n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hl.inv_tendsto_atTop.const_mul (|J| *(2*Real.pi)^2)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) he
  let i := (v n).p.i
  have hs := (e n).corridor.strength
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]
  refine ((lt_div_iff₀ (sq_pos_of_pos i.positive)).mp (h n)).le.trans ?_
  change J*(i.strength/Real.sqrt i.length)^2 ≤ |J| *(2*Real.pi)^2/i.length
  rw [div_pow,Real.sq_sqrt i.length_pos.le,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ i.coupling_pos.le hs 2) (sq_nonneg _) (abs_nonneg _))
    i.length_pos.le

theorem size (hl : Tendsto (length v) atTop atTop)
    (e : ∀ n, WideRecord W φ m L B J (v n).p) :
    Boot.Size W φ (L+1) B (|J| *(2*Real.pi)^2) v := by
  filter_upwards [hl.eventually_ge_atTop 1] with n hn
  obtain ⟨c,hc,h⟩ := (e n).born
  let i := (v n).p.i
  have hs := (e n).corridor.strength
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

theorem reference (hl : Tendsto (length v) atTop atTop)
    (e : ∀ n, WideRecord W φ m L B J (v n).p) : Nonempty (Reference v) := by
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

end WideRecord

/-- Only low orders and one normalized local tail, before each test,
are used along an arbitrary physical family. -/
structure SurveyRange (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (scope : Course (Space Ω) m → Prop) (rates : Contact.Rates) (e : TailRange) : Prop where
  record : ∀ a, scope a → WideRecord W φ m L B J a
  estimates : ∀ K > 0, ∀ᶠ N in atTop, ∀ a : Course (Space Ω) m, a.i.length = N → scope a →
    ∀ j < a.r.k, priorSafe a P j → ∀ t ∈ a.r.arc j,
      LowOrders a P j t (coupling a.i.strength a.i.ε) rates ∧ PeelPoints a P j t e.f e.z K e.c

theorem PeelControl.range (h : PeelControl W φ q m L B J rates e) :
    SurveyRange W φ m L B J (ActiveDomain W φ q m L B J rates) rates e := by
  refine ⟨fun _ ha => ha.1.wide,fun K hK => ?_⟩
  filter_upwards [h K hK] with N hn
  intro a ha he j hj hp t ht
  have hb := he.2
  exact hn a ha he.1 j hj.le t ht
    ⟨fun i hi => hb i (hi.trans hj),fun y hy _ => hb j hj y hy,
      (hb j hj t ht).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩ hp

namespace SurveyRange

theorem origin (h : SurveyRange W φ m L B J scope rates e) (a) (ha : scope a) :
    a.Origin W φ (L+1) B := (h.record a ha).origin

theorem survey (h : SurveyRange W φ m L B J scope rates e)
    (hl : Tendsto (length v) atTop atTop) (ha : ∀ n, (v n).Trusted) :
    ∀ K > 0, ∀ᶠ n in atTop, ∀ j ≤ (v n).j, ∀ t ∈ (v n).p.r.arc j,
      LowOrders (v n).p P j t (coupling (v n).p.i.strength (v n).p.i.ε) rates ∧
      PeelPoints (v n).p P j t e.f e.z K e.c := by
  intro K hK
  filter_upwards [hl.eventually (h.estimates K hK)] with n hn
  intro j hj
  exact hn (v n).p rfl (v n).allowed j (hj.trans_lt (v n).inside) (fun i hi => ha n i (hi.trans_le hj))

end SurveyRange
end Critical.Shield.Method

