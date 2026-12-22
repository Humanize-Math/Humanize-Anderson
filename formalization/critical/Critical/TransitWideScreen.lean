import Critical.MeterHalfScreen

/-! The same finite probe table works with the quarter-rate terminal mesh.
Its layer width and its score threshold stay fixed. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance quarterScoreFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
open Method.Vary
variable {L T α : ℝ} {rates : Contact.Rates} {e : TailRange}

variable {b : ℝ}



theorem capacity_quarter (hp : 0 < β) (hb : β ≤ 1/100000000) :
    ∃ K : ℝ, 1 ≤ K ∧ 1 < (β/2/2/6)^(1/4:ℝ)*K ∧ K*(8*(10*β)*(2*Shield.Frozen.margin 104+1)) < 1 := by
  unfold Shield.Frozen.margin
  let z := (β/2/2/6)^(1/4:ℝ)
  have hz : 0 < z := by unfold z; positivity
  have he : z ^ 4 = β/2/2/6 := by
    unfold z
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ β/2/2/6)]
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


namespace Parameters
variable (p : Parameters α b β) (φ : UnitTorusMollifier) (B : ℝ)

theorem quarter_price (d : Direct.List) (n : ℕ) :
    Gauge.crudePrice (p.candidate φ B d n).half.half = Gauge.crudePrice (p.base φ).half.half := by
  have he : (p.seed φ B).half.half.setup.loss.K = p.referencePlan.half.half.setup.loss.K := by
    change (p.seed φ B).setup.loss.K = p.referencePlan.setup.loss.K
    exact (plan_cost p.positive p.tiny (p.spread_pos φ B)).trans
      (plan_cost p.positive p.tiny zero_lt_one).symm
  rw [Gauge.crudePrice,Gauge.crudePrice,Gauge.historyExponent,Gauge.historyExponent,he]
  rfl

theorem quarter_screen (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (d : Direct.List) (hB : 0 < B) (hT : TalentiSharpSobolev4) :
    ∀ᶠ n in atTop, Screens W φ (p.candidate φ B d n).half.half 2 B
      (Gauge.crudePrice (p.candidate φ B d n).half.half + 13) := by
  obtain ⟨K,hK,hu,h⟩ := capacity_quarter p.positive p.tiny
  exact finite_scores W φ (p.scheme φ B).half.half (Gauge.crudePrice (p.scheme φ B).half.half + 13)
    (L := 2) (by norm_num) hB hT hK hu (reduced_margin h) (p.width φ B) d

end Parameters
end Critical.Shield.Alarm.Selection
