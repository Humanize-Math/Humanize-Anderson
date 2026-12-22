import PaperAlignment.FixedAction
import PaperAlignment.FixedCentered

/-! The two factors of the covariance separately fit into the common
budget for the motion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {x₀ : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot (-N/100)) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime (-N/100)

variable {X : ℝ} (b : g.Large X N) (hx₀ : Allows β w x₀)
  {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ} {θ : ℝ}

private theorem reference_frequency {k : Grid 4} (hk : lowProbe k) : massiveFrequency 1 k ≤ 129 := by
  rcases hk with rfl | ⟨i,j,hk|hk⟩
  · have hh : massiveFrequency 1 0 = 1 := by simp [massiveFrequency,periodicFrequency,squareSum]
    rw [hh]
    norm_num
  · rw [hk]
    change 1 + squareSum (periodicFrequency 1 (Difference.direction i j)) ≤ _
    linarith only [Difference.direction_bound i j]
  · have hi (d : Grid 4) : massiveFrequency 1 (-d) = massiveFrequency 1 d := by
      simp only [massiveFrequency,frequency,squareSum,periodicFrequency,gridPoint,Pi.neg_apply,
        Int.cast_neg,mul_neg,neg_mul,neg_sq]
    rw [hk,hi]
    change 1 + squareSum (periodicFrequency 1 (Difference.direction i j)) ≤ _
    linarith only [Difference.direction_bound i j]

include b in
theorem ref_sharp (ha : N ≤ A) (hk : lowProbe k)
    {x : Coordinates.Kinetic} (hx : ‖x‖ ≤ 1/8) : |refSum t₀ x k| ≤ X := by
  have ht := Mass.pos (-N/100)
  have he : (t₀⁻¹)^2 ≤ X := by
    rw [b.account.ambient,radiusTime,← Real.exp_nat_mul,← Real.exp_neg,←Real.exp_nat_mul,
      Real.exp_le_exp]
    push_cast
    linarith only [ha,g.pos]
  have h₁ : refSymbol x k ≤ 3/2*massiveFrequency 1 k := (cube (0,0,x) hx).upper k
  have h₂ : refShift t₀ x k ≤ t₀⁻¹ := correctionSymbol_le_inv_time ht (refSymbol_pos hx k)
  rw [abs_of_pos (refSum_pos ht hx k),refSum]
  linarith only [h₁,h₂,reference_frequency hk,b.account.large,he,sq_nonneg (t₀⁻¹-8)]

include b hx₀ in
theorem layer_sharp (ha : N ≤ A) (hk : lowProbe k) (z : ℕ → Ω) :
    ‖p.atLayer h x₀ k z‖ ≤ X^3 := by
  refine ((p.read_relation h hx₀ z).layer_bound (r:=refSum t₀ (kinetic x₀) k)
    ((torusOperatorMode_orthonormal 1).norm_eq_one k) (p.read_gap_norm h hx₀ z)).trans ?_
  have h₀ : 4 ≤ X := by linarith only [b.account.large]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (ref_sharp b ha hk hx₀.1) 2
  rw [sq_abs] at h₁
  exact (mul_le_mul h₀ h₁ (sq_nonneg _) b.account.pos.le).trans_eq (by ring)

include h b hx₀ in
theorem centered_sharp (ha : N ≤ A) (z : ℕ → Ω) :
    |p.atCentered x₀ w z| ≤ X^3 := by
  have hp := q.beta
  have ht := Mass.pos (-N/100)
  have hX := b.account.pos
  have hbound (u) : |p.atMatrix x₀ 0 w u| ≤ X^2*2+X := by
    have hh := ref_sharp b ha (k:=0) (Or.inl rfl) hx₀.1
    have h₀ := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at h₀
    exact (p.atMatrix_bound h hx₀ 0 u).trans (add_le_add
      (mul_le_mul h₀ (by linarith only [time_small b]) (by positivity) (sq_nonneg _)) hh)
  have hi : |∫ z, p.atMatrix x₀ 0 w z ∂ν₀| ≤ X^2*2+X := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall (fun u => ?_) :
        ∀ᵐ u ∂ν₀, ‖p.atMatrix x₀ 0 w u‖ ≤ X^2*2+X)).trans_eq (by simp)
    rw [Real.norm_eq_abs]
    exact hbound u
  refine (abs_sub ..).trans ((add_le_add (hbound z) hi).trans ?_)
  rw [pow_succ X 2]
  linarith only [mul_le_mul_of_nonneg_right b.account.large (sq_nonneg X),
    mul_le_mul_of_nonneg_right b.account.one hX.le,hX]

end Shot
end Gauge
end Critical.Shield.Method.Vary
