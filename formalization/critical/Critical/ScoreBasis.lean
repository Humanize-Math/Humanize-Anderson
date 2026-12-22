import Critical.ScoreSelection
import Critical.MeterExponent
import Critical.LocalBasis

/-! The finite table changes neither the spatial separation nor the
Lipschitz exponent. Hence the requested exponential price can be fixed
before choosing the table. -/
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



theorem capacity (hp : 0 < β) (hb : β ≤ 1/100000000) :
    ∃ K : ℝ, 1 ≤ K ∧ 1 < (β/6)^(1/4:ℝ)*K ∧ K*(8*(10*β)*(2*Shield.Frozen.margin 104+1)) < 1 := by
  unfold Shield.Frozen.margin
  let z := (β/6)^(1/4:ℝ)
  have hz : 0 < z := by unfold z; positivity
  have he : z ^ 4 = β/6 := by
    unfold z
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ β/6)]
    norm_num
  have hu : z ≤ 1/100 := by
    apply (pow_le_pow_iff_left₀ hz.le (by norm_num : (0:ℝ) ≤ 1/100)
      (by decide : (4:ℕ) ≠ 0)).mp
    rw [he]
    linarith
  refine ⟨2/z,(le_div_iff₀ hz).mpr (by linarith),?_,?_⟩
  · change 1 < z * (2/z)
    rw [mul_div_cancel₀ _ hz.ne']
    norm_num
  · rw [div_mul_eq_mul_div,div_lt_iff₀ hz]
    have hl := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le hu 3) hz.le
    rw [← pow_succ,he] at hl
    linarith

theorem replace (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hT : TalentiSharpSobolev4) (hB : 0 < B) (hβ : β ≤ 1/100000000)
    (hδ : q.δ ≤ β) (hh : m.H ≤ 104) (hr : m.ReadyBasis φ (2+1) B) :
    ∃ a : Method q.setup, a.H = m.H ∧ a.ReadyBasis φ (2+1) B ∧
      Gauge.crudePrice a = Gauge.crudePrice m ∧ Nonempty (Family a) ∧
      Screens W φ a 2 B (Gauge.crudePrice a + 13) := by
  obtain ⟨K,hK,hu,h⟩ := capacity q.beta hβ
  have hc : 0 ≤ m.width.B := le_trans (by norm_num) m.width.wide
  obtain ⟨d⟩ := Direct.exists_list
  have hs : K*(8*(10*q.setup.δ)*(2*Shield.Frozen.margin m.H+1)) < 1 := by
    change K*(8*(10*q.δ)*(2*Shield.Frozen.margin m.H+1)) < 1
    have hβ' := q.beta
    have hd := q.pos
    have hH := m.pos
    have hK' := zero_lt_one.trans_le hK
    refine lt_of_le_of_lt ?_ h
    unfold Shield.Frozen.margin
    gcongr
  obtain ⟨i,hi⟩ := (finite_scores W φ m (Gauge.crudePrice m + 13)
    (L := 2) (by norm_num) hB hT hK hu hs hc d).exists
  refine ⟨method hc d i m,rfl,⟨hr.power,hr.spread,?_⟩,rfl,⟨family hc d i m⟩,hi⟩
  intro w _ _ k y
  exact ((bank hc d i).list k).norm_le w y

end Critical.Shield.Alarm.Selection
