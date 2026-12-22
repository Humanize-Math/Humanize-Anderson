import Critical.TransitSparseLeg
import Critical.TransitSparseProfile

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseTollInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def blur (s : Gauge W φ m B A) (l : ℕ) :=
  Screen.CutHeat.operator
    (div_pos (s.grid.pos (l+1)) (sq_pos_of_pos s.rolling_good.2.1.1))
    (Seed.χ_measurable (s.grid.t (l+1))) (Seed.χ_range (s.grid.t (l+1)))

def amount (l : ℕ) (i : Fin (s.grid.tiles l).n) (z : ℕ → Ω) :=
  toll (a₀) z (region s l) (measurable_region s l) (blur s l)
    (h.maskRate l z v (V l z)) q.setup.M (s.grid.t (l+1)) i

def pulse (l : ℕ) (z : ℕ → Ω) :=
  bump (a₀) z (blur s l) (h.maskRate l z v (V l z)) q.setup.M (s.grid.t (l+1))

theorem amount_nn (l : ℕ) (i : Fin (s.grid.tiles l).n) (z : ℕ → Ω) :
    0 ≤ amount p h v V l i z :=
  toll_nn (a₀) z _ _ _ _ q.setup.nonneg (s.grid.pos (l+1)) i

theorem pulse_size (l : ℕ) (z : ℕ → Ω) :
    sizeKernel (a₀) (pulse p h v V l z) ≤
      ∑ i, (h.alarmCell l i).indicator (amount p h v V l i) z := by
  have hc : ∀ x, ∃! i, x ∈ region s l i := fun x =>
    ⟨(s.grid.tiles l).label x,rfl,fun _ hi => Eq.symm hi⟩
  let Q := h.maskRate l z v (V l z)
  refine (size (a₀) z _ (measurable_region s l) (blur s l) Q q.setup.nonneg
    (s.grid.pos (l+1)) hc).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hz : z ∈ h.alarmCell l i
  · rw [indicator_of_mem hz]
    rfl
  have he : restricted (region s l) (measurable_region s l) Q i = 0 :=
    vanish _ _ _ _ (h.silent l z v _ i hz)
  rw [indicator_of_not_mem hz,toll,he,norm_zero,mul_zero,zero_mul]

theorem assemble {i : ℕ} (hi : i ≤ j₀) (z : ℕ → Ω)
    (hc : h.Follows z v (fun k => V k z) i (j₀)) :
    sandwich (a₀) z v.2.1 (V (j₀) z) = sandwich (a₀) z v.2.1 (V i z) +
      ∑ l ∈ Finset.Ico i (j₀), pulse p h v V l z := by
  let S l := s.update l (h.maskRate l z v (V l z))
  have hs : V (j₀) z = V i z + ∑ l ∈ Finset.Ico i (j₀), S l :=
    (sub_eq_iff_eq_add'.mp (h.charges z v (fun k => V k z) hc hi le_rfl))
  rw [hs,sandwich,sandwich,add_mul,←add_assoc,mul_add,smul_add]
  congr 1
  rw [Finset.sum_mul,Finset.mul_sum,Finset.smul_sum]
  rfl

theorem dominates {i : ℕ} (hi : i ≤ j₀) (z : ℕ → Ω)
    (hc : h.Follows z v (fun k => V k z) i (j₀)) :
    sizeKernel (a₀) (sandwich (a₀) z v.2.1 (V (j₀) z)) ≤
      sizeKernel (a₀) (sandwich (a₀) z v.2.1 (V i z)) +
        ∑ l ∈ Finset.Ico i (j₀), ∑ j, (h.alarmCell l j).indicator (amount p h v V l j) z := by
  rw [assemble p h v V hi z hc]
  exact (sizeKernel_add _ _ _).trans (add_le_add le_rfl ((sizeKernel_sum _ _).trans
    (Finset.sum_le_sum fun l _ => pulse_size p h v V l z)))

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
