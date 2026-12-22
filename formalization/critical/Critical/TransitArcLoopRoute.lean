import Critical.TransitArcLoopVersion
noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)



def route (μ : Measure Ω) (V : Channels Ω) (k l j i : I) :=
  source3 μ (V k l) (V l j) (V j i) (V i k)

def route₄ (μ : Measure Ω) (V : Channels Ω) (k l j i : I) :=
  d4 μ (V k l) (V l j) (V j i) (V i k)

def routeSum (μ : Measure Ω) (V : Channels Ω) (k l j i : I) :=
  route μ V k j l i + route μ V j l k i + route μ V l k j i

def poles (k l j : I) : Finset I := {k,l,j,k+j-l}

theorem poles_card (k l j : I) : (poles k l j).card ≤ 4 := by
  unfold poles
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)

theorem route_off (h : Balanced μ V) {k l j i : I} (hi : i ∉ poles k l j) :
    route μ V k l j i = route₄ μ V k l j i := by
  simp only [poles,Finset.mem_insert,Finset.mem_singleton,not_or] at hi
  obtain ⟨hk,hl,hj,hz⟩ := hi
  have he : k+j ≠ l+i := fun hh => hz (eq_sub_of_add_eq (by rw [add_comm]; exact hh.symm))
  have ha : k+l+j ≠ l+j+i := fun hh => hk (add_right_cancel
    (show i + (l+j) = k + (l+j) by rw [add_comm i,← hh,add_assoc]))
  have hb : k+l+i ≠ l+j+k := fun hh => hj (add_left_cancel
    (show k+l+i = k+l+j by rw [hh,add_comm _ k,add_assoc]))
  rw [route,route₄]
  simp only [product3]
  exact h.collapse k l l j j i i k (Ne.symm hj) hk ha hb he
    (by rw [add_comm l k];exact fun hx => hl (add_left_cancel hx))
    (by rw [add_comm j i];exact fun hx => hl (add_right_cancel hx.symm))
    (by rw [add_comm j k];exact he.symm)

theorem variation_trace [IsFiniteMeasure μ] {A : Ω → ℝ} {Y : ℝ → Channels Ω}
    (h : Equation μ a t A Y) (k l j : I) :
    Trace a t (fun s => variation μ (Y s) k l j) (routeSum μ (Y t) k l j) := by
  refine ((h.rows l k).three (h.rows k j) (h.rows j l)).congr ?_
  intro i
  rw [d3_roll,chain_source3 (h.rows k j) (h.rows j l) (h.rows l i) (h.rows i k),
    d3_roll,d3_roll ((Y t k i).chain (Y t i j)),
    chain_source3 (h.rows j l) (h.rows l k) (h.rows k i) (h.rows i j),
    chain_source3 (h.rows l k) (h.rows k j) (h.rows j i) (h.rows i l)]
  rfl

end Critical.Tangent.Cubic.Feed
