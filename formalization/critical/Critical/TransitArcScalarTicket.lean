import Critical.TransitArcLoopTicket
import Critical.TransitArcScalarSource
noncomputable section
namespace Critical.Tangent.Cubic.Ordered
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)




open Warm (shade shade_pos shade_weight veil veil_pos anySlot slots all_routes)
open Feed (connector_shade)
variable {Z D E : ℝ} {F G : I → ℂ}
local notation "s" => radiusTime t

def Ticket (a : RealAxis.HeatSymbol) (t Z D : ℝ) (F : I → ℂ) : Prop :=
  ∀ u : Finset I, Z * ‖∑ i ∈ u, coeff a t i * F i‖ ≤ D

theorem Ticket.deriv {f : ℝ → ℂ} (h : Ticket a t Z D F) (ht : Trace a t f F) :
    Z * ‖_root_.deriv f t‖ ≤ D :=
  le_of_tendsto (ht.series.norm.const_mul _) (.of_forall h)

theorem Ticket.add (h : Ticket a t Z D F) (g : Ticket a t Z E G) (hz : 0 ≤ Z) :
    Ticket a t Z (D+E) (fun i => F i+G i) := by
  intro u
  simp only [mul_add,Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hz).trans ?_
  rw [mul_add]
  exact add_le_add (h u) (g u)

theorem Ticket.sum {ι : Type} {W : ι → I → ℂ} {d : ι → ℝ} (S : Finset ι)
    (hz : 0 ≤ Z) (h : ∀ j ∈ S, Ticket a t Z (d j) (W j)) :
    Ticket a t Z (∑ j ∈ S, d j) (fun i => ∑ j ∈ S, W j i) := by
  intro u
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hz).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => h j hj u

theorem Ticket.full (hz : 0 ≤ Z) (hd : 0 ≤ D)
    (h : ∀ i, Z * shade (s) i * ‖F i‖ ≤ s*D) :
    Ticket a t Z (128*Stay.traceMass*D) F := by
  intro u
  have ht := pos t
  have hf : ∑ i ∈ u, ‖coeff a t i‖ * weight (s) i ≤ 128*Stay.traceMass :=
    ((connector_trace a t).1.sum_le_tsum u
      (fun i _ => mul_nonneg (norm_nonneg _) (weight_pos ht i).le)).trans (connector_trace a t).2
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hz).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right hf hd))
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul,mul_left_comm,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply le_of_mul_le_mul_left _ (shade_pos (s) i)
  rw [← mul_assoc, mul_comm (shade _ _) Z]
  exact (h i).trans ((mul_le_mul_of_nonneg_right
    (shade_weight ht.le i) hd).trans_eq (mul_assoc _ _ _))

theorem Ticket.unique (i : I) (hd : 0 ≤ D) (hz : 0 ≤ Z)
    (h : Z * shade (s) i * ‖F i‖ ≤ D)
    (hs : ∀ j, j ≠ i → F j = 0) : Ticket a t Z (8*s*D) F := by
  intro u
  have ht := pos t
  by_cases hi : i ∈ u
  · rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => by rw [hs j hj,mul_zero]),norm_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (connector_shade a t i) (norm_nonneg _)) hz).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (show 0 ≤ 8*s by positivity))
    ring
  rw [Finset.sum_eq_zero (fun j hj => by rw [hs j (ne_of_mem_of_not_mem hj hi),mul_zero]),
    norm_zero,mul_zero]
  positivity

end Critical.Tangent.Cubic.Ordered
