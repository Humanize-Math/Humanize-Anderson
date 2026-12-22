import PaperAlignment.SuppCut
import PaperAlignment.SuppPieces

/-! Local decomposition of the true gated entry. The polynomial
price uses the moment before restriction to the event. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance suppLocalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 90000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
open Alarm.OffBall Vary MeanPath Spatial SmallBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent.Even
variable {κ n H c ρ : ℝ} {D p v o : ℕ}


open Set

theorem single_local {X Y : (ℕ → Ω) → ℂ} {S : Set (ℕ → Ω)} {x : UnitTorus}
    {M a b ε F : ℝ} (hs : MeasurableSet S) (hp : p ≠ 0) (hM : 0 < M) (hF : 0 ≤ F)
    (hy : Measurable[(rawInfo W (Metric.closedBall x ρ)).space] Y)
    (hx : Bound ((ν₀).restrict S) p X a) (hb : Bound ((ν₀).restrict S) (2*p) X b)
    (he : Bound ((ν₀).restrict S) p (fun z => X z - Y z) ε)
    (hf : (ν₀).real Sᶜ ≤ F^p) :
    Pieces W ρ p (fun z => ‖S.indicator X z‖)
      ((a+(ε+M⁻¹*b^2))+F*M) M (ε+M⁻¹*b^2) := by
  let Z := fun z => min ‖Y z‖ M
  let R := S.indicator (fun z => ‖X z‖ - min ‖Y z‖ M)
  have hy' := hy.mono (rawInfo W _).le le_rfl
  have hz : Measurable Z := hy'.norm.min measurable_const
  have hz' (z) : 0 ≤ Z z := le_min (norm_nonneg _) hM.le
  have hr : Bound ν₀ p R (ε+M⁻¹*b^2) := (clip_loss hM hp hy' hb he).indicator hs
  have hu : Bound ν₀ p Z ((a+(ε+M⁻¹*b^2))+F*M) := by
    refine (((hx.norm.indicator hs).sub hr hp).add
      (constant_event hs.compl hp hM.le hF hf) hp).major hz.aestronglyMeasurable
      (.of_forall fun z => ?_)
    by_cases h : z ∈ S
    · simp [R,h,Z]
    simp only [R,indicator_of_not_mem h,indicator_of_mem (show z ∈ Sᶜ from h),
      sub_zero,zero_add,Real.norm_of_nonneg (hz' z),Real.norm_of_nonneg hM.le]
    exact min_le_right _ _
  have hv : Bound ν₀ (2*p) Z M := by
    have hh : Bound ν₀ (2*p) (fun _ => M) M := Bound.constant (Real.norm_of_nonneg hM.le).le
    refine hh.major hz.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (hz' z),Real.norm_of_nonneg hM.le]
    exact min_le_right _ _
  have hz₀ : Measurable[(rawInfo W (Metric.closedBall x ρ)).space] Z := by
    letI : MeasurableSpace (ℕ → Ω) := (rawInfo W (Metric.closedBall x ρ)).space
    exact hy.norm.min measurable_const
  refine ⟨Ω,_,P,fun _ => Z,R,hz.comp measurable_snd,fun _ => hz',
    fun _ => ⟨x,hz₀⟩,fun _ => hu,fun _ => hv,hr,?_⟩
  filter_upwards with z
  rw [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,Real.norm_of_nonneg (norm_nonneg _)]
  by_cases h : z ∈ S
  · simp [R,h,Z]
  simpa [R,h] using hz' z

end Critical.Shield.Method
