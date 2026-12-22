import Critical.TransitArcLoopAge
noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)




open Warm (shade shade_pos shade_weight veil veil_pos anySlot slots all_routes)
variable {D g H : ℝ}


open Set
variable {N σ r y : ℝ} {Y : ℕ → ℝ → Channels Ω} {tick : ℕ → ℝ} {i m : ℕ}
local notation "R" => Origin.root N

def thirdPath (μ : Measure Ω) (Y : ℕ → ℝ → Channels Ω) (k l j : I) (n : ℕ) (u : ℝ) :=
  variation μ (Y n u) k l j

def thirdTurns (μ : Measure Ω) (Y : ℕ → ℝ → Channels Ω) (tick : ℕ → ℝ) (i m : ℕ) (r N σ : ℝ) :=
  ∀ k l j, relativeJumps tick (thirdPath μ Y k l j) i m
    (fun u => thirdLimit N σ r u k l j) ≤ 1/4

def triplePieces (μ : Measure Ω) (V : Channels Ω) (s N σ : ℝ) :=
  Cubic.Pieces μ (anySlot (slots s V)) s (allowanceScale N) (1/Real.sqrt N) (duoScale N σ) 1

theorem advance_third (hn : Wide N) (hs : 0 < σ)
    (hm : Monotone tick) (hi : r ∈ Icc (tick i) (tick (i+1))) (h₀ : i ≤ m) (hr : r ≤ y)
    (hp : Each tick i m r y (fun n u => triplePieces μ (Y n u) (radiusTime u) N σ))
    (hb : Each tick i m r y (fun n u => Balanced μ (Y n u)))
    (hd : Each tick i m r y (fun n u => ∀ k l j,
      Trace a u (thirdPath μ Y k l j n) (routeSum μ (Y n u) k l j)))
    (hj : thirdTurns μ Y tick i m r N σ) (k l j : I) :
    Each tick i m r y (fun n u => veil (radiusTime u) k l j *
      ‖variation μ (Y n u) k l j‖ ≤ thirdCost N σ r u * radiusTime u) := by
  let F n := thirdPath μ Y k l j n
  let A u := thirdLimit N σ r u k l j
  have ha : Rising A := thirdLimit_rising (zero_lt_one.trans_le hn.1) hs r k l j
  have hf : Each tick i m r y (fun n u => HasDerivAt (F n) (deriv (F n) u) u) :=
    fun n h₁ u ht hu => (hd n h₁ u ht hu k l j).diff.hasDerivAt
  have he (u) (x : ℂ) (hx : veil (radiusTime u) k l j * ‖x‖ ≤
      thirdCost N σ r u/4 * radiusTime u) : ‖x‖ ≤ A u/4 := by
    unfold A thirdLimit
    rw [div_right_comm,le_div_iff₀ (veil_pos _ _ _ _),mul_comm ‖x‖]
    exact hx.trans_eq (by ring)
  have hc : Each tick i m r y (fun n u => ‖deriv (F n) u‖ ≤ A u/4 + ‖F n u‖/4) := by
    intro n h₁ u ht hu
    refine le_trans (he u _ ?_) (le_add_of_nonneg_right (by positivity))
    exact (route_trace (hp n h₁ u ht hu) (hb n h₁ u ht hu) k l j (hd n h₁ u ht hu k l j)).trans
      (mul_le_mul_of_nonneg_right ((hn.route_price hs.le).trans (hn.fresh_price hs.le r u)) (pos u).le)
  have hv : ‖F i r‖ ≤ A r/4 := by
    apply he
    have hu := hp i ⟨le_rfl,h₀⟩ r hi ⟨le_rfl,hr⟩
    exact (Warm.all_variation hu k l j).trans (mul_le_mul_of_nonneg_right
      ((hn.variation_price hs.le).trans (hn.initial_price hs.le r)) (pos r).le)
  intro n h₁ u ht hu
  rw [mul_comm,← le_div_iff₀ (veil_pos _ _ _ _)]
  exact ha.control hm hi hf hc hv (hj k l j) n h₁ u ht hu

end Critical.Tangent.Cubic.Feed
