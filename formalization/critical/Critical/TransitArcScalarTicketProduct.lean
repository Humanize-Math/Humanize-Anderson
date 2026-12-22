import Critical.TransitArcScalarTicket
import Critical.TransitArcScalarBook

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

theorem Ticket.more (h : Ticket a t Z D F) (hle : D ≤ E) : Ticket a t Z E F :=
  fun u => (h u).trans hle

theorem Ticket.subtotal {ι : Type} {W : ι → I → ℂ} (S : Finset ι)
    (hz : 0 ≤ Z) (h : ∀ j ∈ S, Ticket a t Z D (W j)) :
    Ticket a t Z (S.card*D) (fun i => ∑ j ∈ S, W j i) := by
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    Ticket.sum (d:=fun _ => D) S hz h

theorem Ticket.product {l m n : ℕ} (hn : l+m = n+1)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : A*B ≤ C)
    (hz : 0 ≤ Z) (k : I) (hs : ∀ j, j ≠ k → F j * G j = 0)
    {x y : ℝ} (hy : 0 ≤ y) (he : x*y = Z * shade (s) k)
    (hf : x * ‖F k‖ ≤ width (s) l * A) (hg : y * ‖G k‖ ≤ width (s) m * B) :
    Ticket a t Z (width (s) n * (8*C)) (fun j => F j * G j) := by
  have ht := pos t
  have hl := width_pos ht l
  have hm := width_pos ht m
  have h₀ : Z * shade (s) k * ‖F k * G k‖ ≤ width (s) l * A * (width (s) m * B) := by
    rw [← he,norm_mul,mul_mul_mul_comm x]
    exact mul_le_mul hf hg (mul_nonneg hy (norm_nonneg _)) (mul_nonneg hl.le hA)
  refine (Ticket.unique (F:=fun j => F j * G j) k
    (by positivity : 0 ≤ width (s) l * A * (width (s) m * B)) hz h₀ hs).more ?_
  rw [← width_pair ht hn]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hC (show (0:ℝ) ≤ 8 by norm_num))
      (show 0 ≤ s * (width (s) l * width (s) m) by positivity))
  ring

def PairCap (n : ℕ) (D E : ℕ → ℝ) (P Q : ℝ) : Prop :=
  ∀ l m, 1 ≤ l → 1 ≤ m → l+m = n+1 → D l * D m ≤ P ∧ E l * D m ≤ Q

end Critical.Tangent.Cubic.Ordered
