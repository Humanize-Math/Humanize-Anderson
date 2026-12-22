import Critical.StripPartition
import Critical.StripCount

/-! The grid and field can be chosen before the initial conditions.
The speed bound holds everywhere, including after a possible exit
from the compact set used for the observable estimates. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Metric
open scoped NNReal Topology
set_option maxHeartbeats 260000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ}

open Lifts Chart

def velocities (π : E →L[ℝ] MatrixData) (V : ℝ) : Set E := {d | ‖π d‖ ≤ V}

theorem velocities_convex (π : E →L[ℝ] MatrixData) (V : ℝ) :
    Convex ℝ (velocities π V) := by
  intro u hu v hv a b ha hb ht
  change ‖π (a • u + b • v)‖ ≤ V
  rw [map_add,map_smul,map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu ha)
    (mul_le_mul_of_nonneg_left hv hb)).trans_eq (by rw [← add_mul,ht,one_mul])

def activeStrip (N : ℝ) (n : ℕ) := N ≤ (n:ℝ)+1 ∧ (n:ℝ) ≤ 4*N

namespace Grid

variable (p : Grid a b) {N K δ c : ℝ} {j : ℕ}

theorem active (ha : -4*N ≤ a) (hb : b ≤ -N) (hj : j < p.n) :
    activeStrip N (p.label j) := by
  have hh := p.mono (Nat.zero_le j) hj.le
  have he' := p.mono (show j+1 ≤ p.n from hj) le_rfl
  rw [p.start] at hh
  rw [p.stop] at he'
  have ht := p.slot j hj
  constructor <;> linarith only [ht.strip.1,ht.strip.2,ht.order,hh,he',ha,hb]

theorem close [CompleteSpace E] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (field : ℕ → StripField E) (π : E →L[ℝ] G) (x : E)
    {V : ℝ} (hv : (p.schedule field).Speed π x V) (hs : V ≤ 1/2)
    (hj : j < p.n) (ht : t ∈ (p.schedule field).arc j) :
    dist (π ((p.schedule field).piece x j t)) (π ((p.schedule field).node x j))
      ≤ (1/(p.label j:ℝ)^4)/2 := by
  have hh := (p.schedule field).anchor π x hv hj ht
  refine hh.trans ((mul_le_mul hs
    ((sub_le_sub ht.2 le_rfl).trans (p.scheduled field hj).length)
    (sub_nonneg.mpr ht.1) (by norm_num)).trans_eq ?_)
  ring

end Grid
end Critical.Trajectory
