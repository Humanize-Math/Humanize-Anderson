import Critical.TransitFilteredFee
import Critical.TransitFilteredAssemble
import Critical.TransitSparseColumns

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredPayInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Room
variable (v : Input) (V : ℕ → (ℕ → Ω) → UnitTorusOperator)

def combinedPrice (l : ℕ) (i : Fin (s.grid.tiles l).n) (z : ℕ → Ω) :=
  pairedFee (a₀) (b₀) z (region s l) (measurable_region s l) (blur s l) (h.mask l z)
    q.setup.M (s.grid.t (l+1)) (sandwich (b₀) z v.2.1 (V (i₀) z))
      (leftLeg p r h z l) (rightLeg p r h z l) i + amount p h v V l i z

def pairAt (l : ℕ) (z : ℕ → Ω) :=
  pairCost (a₀) (b₀) z (sandwich (b₀) z v.2.1 (V (i₀) z)) (leftLeg p r h z l)
    (rightLeg p r h z l) (s.update l (h.mask l z))

def payAt (l : ℕ) (z : ℕ → Ω) :=
  sizeKernel (a₀) (pairAt p r h v V l z) + sizeKernel (a₀) (pulse p h v V l z)

theorem covered (l : ℕ) (z : ℕ → Ω) :
    payAt p r h v V l z ≤
      ∑ i, (h.alarmCell l i).indicator (combinedPrice p r h v V l i) z := by
  have hc : ∀ x, ∃! i, x ∈ region s l i := fun x =>
    ⟨(s.grid.tiles l).label x,rfl,fun _ hi => Eq.symm hi⟩
  refine (add_le_add (paired_size (a₀) (b₀) z _ (measurable_region s l) (blur s l)
    (h.mask l z) q.setup.nonneg (s.grid.pos _) hc _ _ _)
      (pulse_size p h v V l z)).trans_eq ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hz : z ∈ h.alarmCell l i
  · rw [indicator_of_mem hz,indicator_of_mem hz]
    rfl
  have he := vanish _ (measurable_region s l) _ i (inactive h i hz)
  simp only [indicator_of_not_mem hz,pairedFee,turn,he,norm_zero,mul_zero,zero_mul,add_zero]

theorem total_pay (hi : i₀ ≤ j₀) (z : ℕ → Ω)
    (hc : h.Follows z v (fun k => V k z) (i₀) (j₀)) :
    sizeKernel (a₀) (sandwich (a₀) z v.2.1 (V (j₀) z)) ≤
      sizeKernel (a₀) (pure (a₀) (b₀) z (sandwich (b₀) z v.2.1 (V (i₀) z))) +
      ∑ l ∈ Finset.Ico (i₀) (j₀), payAt p r h v V l z := by
  rw [assemble p h v V hi z hc,telescope p r h hi z]
  simp only [payAt,Finset.sum_add_distrib,← add_assoc]
  refine (sizeKernel_add _ _ _).trans (add_le_add ?_ (sizeKernel_sum _ _))
  exact (sizeKernel_add _ _ _).trans (add_le_add le_rfl (sizeKernel_sum _ _))

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
