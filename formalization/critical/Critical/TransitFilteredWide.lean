import Critical.TransitFilteredInputs
import Critical.TransitSparseMarked

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredWideInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


namespace Sparse
local notation "n₀" => (⌊A⌋₊:ℝ)

theorem later_base (he : x ≤ y) : 1 ≤ (a₀).base/(b₀).base^2 := by
  refine (le_div_iff₀ (sq_pos_of_pos (b₀).base_pos)).mpr ?_
  rw [one_mul,sq]
  refine (mul_le_of_le_one_left (b₀).base_pos.le (show (b₀).base ≤ 1 by
    rw [(b₀).base_eq]; linarith only [Real.exp_pos (-(b₀).S)])).trans ?_
  rw [(a₀).base_eq,(b₀).base_eq]
  exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (p.later r h he))) _

include p in
theorem wide_blur (ha : Threshold q 0 (5*A/4)) (ha' : 40000 ≤ A)
    (hx : -A/88 ≤ x) (hy' : y ≤ 0) {l : ℕ} (hl : l < j₀) (hb : Broad s x l)
    {T U : UnitTorusOperator} (hd : U = T ∨ U = T.adjoint)
    {f : UnitTorusL2} (hf : Prefilter (warm_pos (b₀).positive) (ceiling A) (leakage n₀) f) :
    ∀ᵐ u ∂(volume : Measure UnitTorus), ‖blur s l (U f) u‖ ≤
      readingCost (warm_pos (b₀).positive) n₀ (ceiling A) (leakage n₀) T := by
  have ht := s.grid.pos (l+1)
  have hn := s.rolling_good.2.1.1
  let t := s.grid.t (l+1)/n₀^2
  have h₁ : 2*t ≤ 1 := by
    have hu : s.grid.t (l+1) ≤ 1 :=
      ((s.grid.increasing hl p.bound).trans (s.grid.onArc p.bound p.arc).before).trans
        (show (a₀).S ≤ 1 by rw [p.contact_exp h,Real.exp_le_one_iff];linarith only [hy'])
    unfold t
    rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hn),one_mul]
    have hi : 2 ≤ n₀ := by linarith only [Nat.lt_floor_add_one A,ha']
    nlinarith only [hu,hi]
  have h₂ : (b₀).S/8 ≤ t := by rw [r.contact_exp h];exact hb
  have h₃ : (b₀).S/16 < t := by linarith only [h₂,(b₀).positive]
  refine filtered_blur ht hn hd hf h₃ ?_
  intro u
  exact ⟨suffix_vector r h ha hx _ (by change t - (b₀).S/16 ≤ 1;linarith only [h₁,(b₀).positive])
    (by change (b₀).S/16 ≤ t - (b₀).S/16;linarith only [h₂]) _,
    suffix_vector r h ha hx _ h₁ (by linarith only [h₂,(b₀).positive]) _⟩

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
