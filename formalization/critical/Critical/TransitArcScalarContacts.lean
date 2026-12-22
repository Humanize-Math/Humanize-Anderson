import Critical.TransitArcScalarTicketProduct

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
local notation "s" => radiusTime t
variable {F G F' G' : I → ℂ} {X Y : I → ℝ}
variable {Z P Q A B C D : ℝ} {l m n : ℕ}

def Both (a : RealAxis.HeatSymbol) (t Z : ℝ) (n : ℕ) (P Q : ℝ)
    (F G F' G' : I → ℂ) : Prop :=
    Ticket a t Z (width (radiusTime t) n * (8*P)) (fun k => F k * G k) ∧
    Ticket a t Z (width (radiusTime t) n * (16*Q)) (fun k => F' k * G k + F k * G' k)

theorem Ticket.contacts (hn : l+m = n+1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hp : A*B ≤ P) (hq : C*B ≤ Q) (hq' : A*D ≤ Q)
    (hz : 0 ≤ Z) (u v : I) (hu : ∀ j, j ≠ u → F j = 0) (hv : ∀ j, j ≠ v → G j = 0)
    (hy : ∀ k, 0 ≤ Y k) (he : ∀ k, X k * Y k = Z * shade (s) k)
    (hf : ∀ k, X k * ‖F k‖ ≤ width (s) l * A ∧ X k * ‖F' k‖ ≤ width (s) l * C)
    (hg : ∀ k, Y k * ‖G k‖ ≤ width (s) m * B ∧ Y k * ‖G' k‖ ≤ width (s) m * D) :
    Both a t Z n P Q F G F' G' := by
  constructor
  · exact Ticket.product (F:=F) (G:=G)
      hn hA hB hp hz u (fun j hj => by rw [hu j hj,zero_mul])
      (hy u) (he u) (hf u).1 (hg u).1
  have hx := Ticket.product (a:=a) (F:=F') (G:=G)
    hn hC hB hq hz v (fun j hj => by rw [hv j hj,mul_zero])
    (hy v) (he v) (hf v).2 (hg v).1
  have hy' := Ticket.product (a:=a) (F:=F) (G:=G')
    hn hA hD hq' hz u (fun j hj => by rw [hu j hj,zero_mul])
    (hy u) (he u) (hf u).1 (hg u).2
  exact (hx.add hy' hz).more (le_of_eq (by ring))

end Critical.Tangent.Cubic.Ordered
