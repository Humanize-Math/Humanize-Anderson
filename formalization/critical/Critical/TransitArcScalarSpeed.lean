import Critical.TransitArcScalarFaceCost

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

def slope (d : ℕ) (u v : ℝ) := d * slotCost d u v

variable {B : Ω → ℝ} {Y : ℝ → Channels Ω}
variable [IsProbabilityMeasure μ]

/-- A bound for both differentiated and undifferentiated cumulants.
Only the undifferentiated field needs to transform under translations. -/
theorem Book.speed (h : Book μ (Y t) (s) (n+1) D E) (hc : PairCap n D E P Q)
    (hr : ∀ i j, r.Frequency i j (Y t i j).value)
    (he : Equation μ a t B Y) (p q : ι → I) :
    let Z := tube (s) p q
    Z * ‖deriv (fun u => raw μ (nodes (Y u) p q)) t‖ ≤
      width (s) n * slope n (D (n+1)) (8*P) ∧
    Z * ‖deriv (fun u => linear μ (nodes (Y u) p q)) t‖ ≤
      width (s) n * slope n (E (n+1)) (16*Q) := by
  intro Z
  let V := Y t
  have hz : 0 ≤ Z := (tube_pos _ _ _).le
  have hf (i : ι) := h.face (a:=a) p q i hc hr
  obtain ⟨h₁,h₂⟩ := source he p q
  constructor
  · have hh := Ticket.subtotal (W:=fun i k => branch μ (nodes V p q) (V (p i) k) (V k (q i)) i)
      Finset.univ hz (fun i _ => (hf i).1)
    refine (hh.deriv h₁).trans_eq ?_
    rw [Finset.card_univ,slope,mul_left_comm]
  have hh := Ticket.subtotal (W:=fun i k => response μ (nodes V p q) (V (p i) k) (V k (q i)) i)
    Finset.univ hz (fun i _ => (hf i).2)
  refine (hh.deriv h₂).trans_eq ?_
  rw [Finset.card_univ,slope,mul_left_comm]

end Critical.Tangent.Cubic.Ordered
