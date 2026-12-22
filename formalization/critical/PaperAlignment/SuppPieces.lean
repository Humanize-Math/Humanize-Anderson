import PaperAlignment.SuppFee
import PaperAlignment.SuppUnion

/-! Uniform polynomial unions of physical events. No independence is
required among events. Only the local decomposition of the tested
variable, not its restriction to any rare event, is used as input. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance suppPiecesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 90000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
open Alarm.OffBall Vary MeanPath Spatial SmallBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent.Even
variable {κ n H c ρ : ℝ} {D p v o : ℕ}

/-- The two prices are respectively polynomial in L^p and exponential
in L^(2p). The remainder is already below the requested precision. -/
def LocalPieces (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (p D v o : ℕ) (n ρ c H : ℝ) (Z : (ℕ → Ω) → ℂ) : Prop :=
  Pieces W ρ p (fun z => ‖Z z‖) (n^D*H) (Real.exp (c*n)*H) ((n^(v+o+1))⁻¹*H)

def BallEvent (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (p : ℕ) (n ρ κ c : ℝ) (E : Set (ℕ → Ω)) : Prop :=
  MeasurableSet E ∧ ∀ x : UnitTorus,
    SmallBall.Tail ν₀ (rawInfo W (Metric.closedBall x ρ)).space E
      (Real.exp (-κ*n)) (Real.exp (-SmallBall.exponent p c*n))

theorem polynomial_union
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hp : 2 ≤ p) (hκ : 0 < κ) (D v o : ℕ) :
    ∀ᶠ n in atTop, ∀ {ρ H c : ℝ} {Z : (ℕ → Ω) → ℂ}, 0 ≤ H → Measurable Z →
      LocalPieces W p D v o n ρ c H Z →
      ∀ {ι : Type} (I : Finset ι) (S : ι → Set (ℕ → Ω)), (I.card:ℝ) ≤ n^o →
        (∀ i ∈ I, BallEvent W p n ρ κ c (S i)) →
        Bound ν₀ p ((⋃ i ∈ I, S i).indicator Z) ((n^v)⁻¹*H) := by
  filter_upwards [fee_all hκ hp D v o,eventually_gt_atTop (0:ℝ)] with n h hn
  intro ρ H c Z hH hZ hl ι I S hI he
  let C := Tangent.Even.fee p n (min 1 κ) (SmallBall.exponent p c) (n^D*H) (Real.exp (c*n)*H)
        + (n^(v+o+1))⁻¹*H
  have hc : 0 ≤ C := by unfold C Tangent.Even.fee; positivity
  have hh (i) (hi : i ∈ I) : Bound ν₀ p ((S i).indicator Z) C := by
    obtain ⟨hm,ht⟩ := he i hi
    have hu : Bound ν₀ p ((S i).indicator (fun z => ‖Z z‖)) C := by
      refine Pieces.restrict hl hp hZ.norm hm ?_
      intro x X hx
      have hh := (ht x).joint_bound (rawInfo W _).le hm X hx
      refine hh.trans (add_le_add ?_ le_rfl)
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hn.le)) measureReal_nonneg
    refine hu.major (hZ.indicator hm).aestronglyMeasurable (.of_forall fun z => ?_)
    by_cases hz : z ∈ S i <;> simp [hz]
  exact (indicator_union I S (by omega) hZ.aestronglyMeasurable
    (fun i hi => (he i hi).1) hh).mono ((mul_le_mul_of_nonneg_right hI hc).trans (h hH))

end Critical.Shield.Method
