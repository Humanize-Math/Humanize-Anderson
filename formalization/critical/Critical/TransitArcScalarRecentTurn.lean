import Critical.TransitArcScalarRecentIntegral

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 440000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℝ → Channels Ω}
variable {K N σ d e r : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos continuum)
open LinearFlow.Meter.Trace
local notation "I" => Grid 4

open Origin
local notation "H" => Origin.root N
variable {b v s : ℝ}

open LinearFlow.Meter (metricSymbol)
open Shield.Alarm.Mass (radius_deriv)
variable {B V₀ : ℝ → ℝ} {β ν : ℝ}


open Warm (shade shade_pos shade_le smooth)
open TwoLoop.Return.Difference.Fourth (remainder)
open Set
variable {tick : ℕ → ℝ} {i j : ℕ} {F G : ℕ → ℝ → I → ℝ} {D : ℝ} {k : I}

def TurnAt (F : ℕ → ℝ → I → ℝ) (tick : ℕ → ℝ) (D : ℝ) (l : ℕ) :=
  let v := tick (l+1)
  ∀ k : I, shade (radiusTime v) k*(radiusTime v * |F (l+1) v k - F l v k|) ≤ D

theorem turn_at {l : ℕ} (h : TurnAt F tick D l) (hu : tick (l+1) ≤ t)
    (hs : radiusTime t ≤ N*radiusTime (tick (l+1))) (hn : 0 ≤ N) (k : I) :
    let v := tick (l+1)
    pay (radiusTime t) k * ‖offset F k (l+1) v - offset F k l v‖ ≤ 2*N*D +
      64 * ‖Match.project (F (l+1) v) - Match.project (F l v)‖ := by
  intro v
  let f := F (l+1) v - F l v
  let u := radiusTime t
  let x := radiusTime v
  have hp : 0 < u := pos t
  have hx : 0 < x := pos v
  have he : u ≤ N*x := hs
  have hw : x ≤ u := earlier_radius hu
  have hh : shade u k^2 ≤ shade u k := by
    rw [sq]
    exact mul_le_of_le_one_left (shade_pos _ _).le (shade_le hp.le k)
  have hc : pay u k * |f k| ≤ N*D := by
    have hz : shade x k*(x*|f k|) ≤ D := h k
    unfold pay
    refine (mul_le_mul_of_nonneg_right (mul_le_mul (hh.trans (shade_anti hw k))
      he hp.le (shade_pos x k).le) (abs_nonneg _)).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hz hn)
  have h₀ : pay u k * |f 0| ≤ N*D := by
    have hz : shade x 0*(x*|f 0|) ≤ D := h 0
    rw [shade_formula] at hz
    simp [frequency,squareSum,periodicFrequency,gridPoint] at hz
    have ht : pay u k ≤ u :=
      mul_le_of_le_one_left hp.le (hh.trans (shade_le hp.le k))
    refine (mul_le_mul_of_nonneg_right (ht.trans he) (abs_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hz hn
  have h₁ := marked_future hp.le (le_refl ‖Match.project f‖) k
  have h₂ : |remainder f k| ≤ |f k|+|f 0|+|metricSymbol (Match.project f) k| := by
    change |f k-f 0- -metricSymbol (Match.project f) k| ≤ _
    rw [sub_neg_eq_add]
    exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  rw [Real.norm_eq_abs,offset,offset,← Cubic.remainder_sub,← map_sub]
  change pay u k * |remainder f k| ≤ _ + 64 * ‖Match.project f‖
  refine (mul_le_mul_of_nonneg_left h₂ (pay_pos hp k).le).trans ?_
  rw [mul_add,mul_add]
  exact add_le_add (by linarith only [hc,h₀])
    (by rw [pay,mul_assoc];exact h₁)

theorem turn_total (hm : Monotone tick) (hi : r ∈ Icc (tick i) (tick (i+1)))
    (hj : t ∈ Icc (tick j) (tick (j+1))) (hn : 0 ≤ N) (hs : radiusTime t ≤ N*radiusTime r)
    (h : ∀ l ∈ Finset.Ico i j, TurnAt F tick D l) (k : I) :
    pay (radiusTime t) k*jumps tick (offset F k) i j ≤
      ((Finset.Ico i j).card:ℝ)*(2*N*D) +
      64*jumps tick (fun n y => Match.project (F n y)) i j := by
  rw [jumps,jumps,Finset.mul_sum,Finset.mul_sum,← nsmul_eq_mul,← Finset.sum_const,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l hl => ?_
  obtain ⟨hl₀,hl₁⟩ := Finset.mem_Ico.mp hl
  have ha := earlier_radius (hi.2.trans (hm (Nat.succ_le_succ hl₀)))
  exact turn_at (h l hl) ((hm hl₁).trans hj.1)
    (hs.trans (mul_le_mul_of_nonneg_left ha hn)) hn k

end Critical.Tangent.Cubic.Feed.Scalar
