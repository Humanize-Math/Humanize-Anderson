import PaperAlignment.PowerLensContactIntervals

/-! A simultaneous bound for the old subintervals of the actual motion process. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensContactPrefix : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

open Shot.Backheat Room Shot.Thermal Tangent.FreeSum Alarm.OffBall
variable [HeatRatio]
variable {r D γ : ℝ} {a v o : ℕ}


variable {G κ : ℝ} {E : Set (ℕ → Ω)}



def motionFront (N A θ y : ℝ) (i l : ℕ) :=
  (Finset.Ico i l).filter (fun j => A^23*Tangent.Radii.radius N A θ j ≤ Real.exp y)

def motionEnd (N A θ y : ℝ) (l : ℕ) :=
  (Finset.range l).filter (fun j => Real.exp y < A^23*Tangent.Radii.radius N A θ j)

theorem motion_partition_at (h : Fit N A θ) (hg : Regime C N θ)
    {i l : ℕ} (hi : i ≤ l) (hl : l ≤ endIndex)
    (hu : A^23*rad i ≤ Real.exp y) (u : ℕ → ℂ) :
    ∑ j ∈ Finset.Ico i l, u j = (∑ j ∈ motionFront N A θ y i l, u j)
         + (∑ j ∈ motionEnd N A θ y l, u j) := by
  have ha := zero_lt_one.trans h.positive
  have ha' := ha.trans_le h.low
  unfold motionFront motionEnd
  rw [←Finset.sum_filter_add_sum_filter_not (Finset.Ico i l)
    (fun j => A^23*rad j ≤ Real.exp y) u]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext j
  simp only [Finset.mem_filter,Finset.mem_Ico,Finset.mem_range,not_le]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h' => ⟨⟨le_of_not_gt fun hj =>
    (not_le_of_gt h'.2) ((mul_le_mul_of_nonneg_left (contact_rad_mono h hg hj.le (hi.trans hl))
      (by positivity)).trans hu),h'.1⟩,h'.2⟩⟩

theorem motion_front_bound {e : s.Shot y} (hreg : Regime C N θ)
    (hk : k ≤ endIndex) (hs : rad k ≤ Real.exp y) (hl : 2/θ ≤ Real.log N)
    (hk' : 0 < κ) (hQ : 0 ≤ d.mildFullMajor hσ X H k)
    (ha : d.LensMotionObserved hσ X H a (v+1) o e κ E)
    {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω))
    (hI : (I.card:ℝ) ≤ A^o) (hT : ∀ l ∈ I, d.ScaleGate y (T l))
    (hS : MeasurableSet (⋃ l ∈ I, T l)) (u : PT) :
    ∃ V : (ℕ → Ω) → ℝ,
      Bound ((ν₀).restrict (E ∩ (⋃ l ∈ I, T l))) 128 V ((A^v)⁻¹*d.mildFullMajor hσ X H k) ∧
      ∀ᵐ z ∂(ν₀).restrict (E ∩ (⋃ l ∈ I, T l)), ∀ (i l : ℕ), l ≤ endIndex →
        Real.exp y ≤ A^a*rad i →
        ‖∑ j ∈ motionFront N A θ y i l, d.mildReport e hσ j X u z‖ ≤ V z := by
  let L := (Finset.range (endIndex)).filter
    (fun j => Real.exp y ≤ A^a*rad j ∧ A^23*rad j ≤ Real.exp y)
  let U := fun j => d.mildReport e hσ j X u
  let ν := (ν₀).restrict (E ∩ (⋃ l ∈ I, T l))
  let Q := d.mildFullMajor hσ X H k
  have hA := s.pos
  have h₁ : ∀ j ∈ L, Capped ν 128 (U j) ((A^(v+1))⁻¹*Q) := by
    intro j hj
    obtain ⟨hj,h₁,h₂⟩ := Finset.mem_filter.mp hj
    refine (ha hk (Finset.mem_range.mp hj) hs h₁ h₂ I T hI hT hS u).mono ?_
    have he := dist_nonneg (x:=u.1) (y:=u.2)
    apply mul_le_of_le_one_left (mul_nonneg (by positivity) hQ)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk'.le)
      (div_nonneg he (Real.exp_pos _).le))
  obtain ⟨V,hV,hV'⟩ := contact_sum_caps L h₁
  refine ⟨V,hV.mono ?_,?_⟩
  · have hc : (L.card:ℝ) ≤ A := by
      refine le_trans ?_ (contact_range_bound d.fit hl)
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    refine (mul_le_mul_of_nonneg_right hc (by unfold Q; positivity)).trans_eq ?_
    unfold Q
    rw [pow_succ]
    field_simp
    all_goals ring
  filter_upwards [hV'] with z hz i l hlu hi
  apply hz
  intro j hj
  obtain ⟨hj,hu⟩ := Finset.mem_filter.mp hj
  obtain ⟨hij,hjl⟩ := Finset.mem_Ico.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hjl.trans_le hlu),
    hi.trans (mul_le_mul_of_nonneg_left (contact_rad_mono d.fit hreg hij (hjl.le.trans hlu))
      (by positivity)),hu⟩


end Board
end Gauge
end Critical.Shield.Method.Vary
end
