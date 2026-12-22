import Critical.TransitArcScalarPairs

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
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D E : ℕ → ℝ} {P Q : ℝ}
variable {Γ : Type} [MeasurableSpace Γ] {r : Action μ Γ}
local notation "s" => radiusTime t
local notation "n" => Fintype.card ι

def slotCost (d : ℕ) (u v : ℝ) :=
  128*Stay.traceMass*u + (2:ℝ)^(d-1)*v

variable (p q : ι → I) (i : ι)
variable (h : Book μ V (radiusTime t) (Fintype.card ι+1) D E) (hc : PairCap (Fintype.card ι) D E P Q)
    (hr : ∀ i j, r.Frequency i j (V i j).value)
include h hc hr

theorem Book.face :
    let Z := tube (s) p q
    Ticket a t Z (width (s) n * slotCost n (D (n+1)) (8*P))
      (fun k => branch μ (nodes V p q) (V (p i) k) (V k (q i)) i) ∧
    Ticket a t Z (width (s) n * slotCost n (E (n+1)) (16*Q))
      (fun k => response μ (nodes V p q) (V (p i) k) (V k (q i)) i) := by
  intro Z
  let H := hierarchyRemaining i
  let X := fun k => two (nodes V p q) (V (p i) k) (V k (q i)) H
  let L := fun (S : Finset ι) k => one (nodes V p q) (V (p i) k) S
  let R := fun (S : Finset ι) k => one (nodes V p q) (V k (q i)) (H \ S)
  have hc' : (H.powerset.card:ℝ) = (2:ℝ)^(n-1) := by
    have hh : H.card = n-1 := by have he : H.card + 1 = n := order_erase i; omega
    rw [Finset.card_powerset,hh]
    norm_cast
  have hz : 0 ≤ Z := (tube_pos _ _ _).le
  have hw := (width_pos (pos t) n).le
  have hf (S : Finset ι) (hS : S ∈ H.powerset) :=
    h.pair_tickets (a:=a) p q i hc hr (Finset.mem_powerset.mp hS)
  constructor
  · have hm := Ticket.full (a:=a) (F:=fun k => raw μ (X k)) hz
      (mul_nonneg hw (h.plain (n+1))) (fun k => (h.double p q i k).1)
    have hh := Ticket.subtotal (a:=a) (W:=fun S k => raw μ (L S k) * raw μ (R S k))
      H.powerset hz (fun S hS => (hf S hS).1)
    refine (hm.add hh hz).more (le_of_eq ?_)
    rw [slotCost,hc']
    ring
  have hm := Ticket.full (a:=a) (F:=fun k => linear μ (X k)) hz
    (mul_nonneg hw (h.marked (n+1))) (fun k => (h.double p q i k).2)
  have hh := Ticket.subtotal (a:=a) (W:=fun S k =>
    linear μ (L S k) * raw μ (R S k) + raw μ (L S k) * linear μ (R S k))
    H.powerset hz (fun S hS => (hf S hS).2)
  refine (hm.add hh hz).more (le_of_eq ?_)
  rw [slotCost,hc']
  ring

end Critical.Tangent.Cubic.Ordered
