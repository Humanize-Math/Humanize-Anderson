import Critical.TransitArcScalarHit

noncomputable section
namespace Critical.Tangent.Cubic.Ordered
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 160000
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

variable (p q : ι → I) (i : ι)
variable (h : Book μ V (radiusTime t) (Fintype.card ι+1) D E) (hc : PairCap (Fintype.card ι) D E P Q)
    (hr : ∀ i j, r.Frequency i j (V i j).value)

private theorem bind_card {a b c d : ℕ} (h : a+b=c) (e : c+1=d) :
    (b+1)+(a+1) = d+1 := by omega

include h hc hr in
theorem Book.pair_tickets {S : Finset ι} (hs : S ⊆ hierarchyRemaining i) :
    Both a t (tube (s) p q) n P Q
      (fun j => raw μ (one (nodes V p q) (V (p i) j) S))
      (fun j => raw μ (one (nodes V p q) (V j (q i)) (hierarchyRemaining i \ S)))
      (fun j => linear μ (one (nodes V p q) (V (p i) j) S))
      (fun j => linear μ (one (nodes V p q) (V j (q i)) (hierarchyRemaining i \ S))) := by
  have hn : (S.card+1)+((hierarchyRemaining i \ S).card+1) = n+1 := by
    have hu : (hierarchyRemaining i \ S).card + S.card = (hierarchyRemaining i).card :=
      Finset.card_sdiff_add_card_eq_card hs
    have he := order_erase i
    exact bind_card hu he
  have hl : 1 ≤ (S.card+1) := Nat.succ_pos _
  have hm : 1 ≤ ((hierarchyRemaining i \ S).card+1) := Nat.succ_pos _
  obtain ⟨hp,hq⟩ := hc (S.card+1) ((hierarchyRemaining i \ S).card+1) hl hm hn
  have hq' : D (S.card+1) * E ((hierarchyRemaining i \ S).card+1) ≤ Q := by
    rw [mul_comm]
    exact (hc ((hierarchyRemaining i \ S).card+1) (S.card+1) hm hl ((Nat.add_comm _ _).trans hn)).2
  exact glue (ι:=ι)
    (F:=fun j => raw μ (one (nodes V p q) (V (p i) j) S)) (G:=fun j => raw μ (one (nodes V p q) (V j (q i)) (hierarchyRemaining i \ S)))
    (F':=fun j => linear μ (one (nodes V p q) (V (p i) j) S)) (G':=fun j => linear μ (one (nodes V p q) (V j (q i)) (hierarchyRemaining i \ S)))
    (X:=fun k => tube (s) (put p (p i) S) (put q k S))
    (Y:=fun k => tube (s) (put p k (hierarchyRemaining i \ S)) (put q (q i) (hierarchyRemaining i \ S)))
    (a:=a) (t:=t) (l:=(S.card+1)) (m:=((hierarchyRemaining i \ S).card+1)) (Z:=tube (s) p q) hn
    h.plain h.marked
    hp hq hq' (tube_pos (s) p q).le (pole p q (p i) S) (pole q p (q i) (hierarchyRemaining i \ S))
    (fun j hj => support_left (p:=p) (q:=q) (S:=S) (l:=p i) hr hj)
    (fun j hj => support_right (p:=p) (q:=q) (S:=(hierarchyRemaining i \ S)) (m:=q i) hr hj)
    (fun k => (tube_pos (s) (put p k (hierarchyRemaining i \ S)) (put q (q i) (hierarchyRemaining i \ S))).le)
    (fun k => tube_pair (s) p q k S i hs)
    (h.hit p q (S:=S) ((Nat.le_add_right _ _).trans_eq hn) (fun _ => p i) id)
    (h.hit p q (S:=hierarchyRemaining i \ S) ((Nat.le_add_left _ _).trans_eq hn) id (fun _ => q i))

end Critical.Tangent.Cubic.Ordered
