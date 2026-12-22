import Critical.TransitArcTurnUndo

noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcTurnCostInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
open scoped ENNReal ContinuousMap
local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)


variable {U : Tap → Slot Ω} {s D g H : ℝ} {U₀ V : Channels Ω}




variable {X Y : Tap → Slot Ω} {r C A ε σ N : ℝ}

theorem cell_cost (h : CellBudget s r C) {n : ℕ} (hn : n ≤ 7)
    (ha : 0 ≤ A) (he : 0 ≤ ε) (hd : 32*overhead C r*A*ε ≤ D) :
    2*Real.exp 2*C^n*A*ε ≤ D := by
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ha) he) hd
  rw [overhead]
  have hr := one_le_pow₀ (n:=4) h.large
  have hc := zero_le_one.trans h.cost
  have hh := pow_le_pow_right₀ h.cost hn
  have hx := le_mul_of_one_le_left (show 0 ≤ Real.exp 2*C^7 by positivity) hr
  linarith only [hx,mul_le_mul_of_nonneg_left hh (Real.exp_pos 2).le,
    show 0 ≤ Real.exp 2*C^7 by positivity]

structure Boundary (μ : Measure Ω) (X Y : Tap → Slot Ω) (s D σ : ℝ) : Prop where
  core : size₂ (raw₂ μ Y - raw₂ μ X) ≤ ENNReal.ofReal D
  pair : size₂ (pulse₂ μ Y - pulse₂ μ X) ≤ ENNReal.ofReal (D*σ)
  angle : bill s (pulse₂ μ Y - pulse₂ μ X) ≤ s*(D*σ)
  triple : size₃ (pulse₃ μ Y - pulse₃ μ X) ≤ ENNReal.ofReal (D*σ*s)

theorem boundary_of_across (hc : CellBudget s r C) (ha : 0 ≤ A) (he : 0 ≤ ε)
    (hs : 0 ≤ σ) (hd : 32*overhead C r*A*ε ≤ D)
    (h₁ : Across₂ s r A ε (raw₂ μ X) (raw₂ μ Y))
    (h₂ : Across₂ s r (A*σ) ε (pulse₂ μ X) (pulse₂ μ Y))
    (h₃ : Across₃ s r (A*σ) ε (pulse₃ μ X) (pulse₃ μ Y)) :
    Boundary μ X Y s D σ := by
  have hh : 32*overhead C r*(A*σ)*ε ≤ D*σ :=
    le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hd hs)
  have ht := hc.positive.le
  exact ⟨(h₁.size_bound hc he).trans (ENNReal.ofReal_le_ofReal (cell_cost hc (by decide) ha he hd)),
    (h₂.size_bound hc he).trans (ENNReal.ofReal_le_ofReal (cell_cost hc (by decide)
      (mul_nonneg ha hs) he hh)),
    (h₂.weighted hc he).trans (mul_le_mul_of_nonneg_left hh ht),
    (h₃.size_bound hc he).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (cell_cost hc (by decide) (mul_nonneg ha hs) he hh) ht))⟩

structure Turns (μ : Measure Ω) (U V : Channels Ω) (s D σ : ℝ) : Prop where
  core : ∀ l, damping s l * ‖Feed.C μ V l - Feed.C μ U l‖ ≤ D
  angle : ∀ k, frequency k ≤ 128 → ∀ l, damping s l *
    ‖angular (fun i => Feed.marked μ V i l - Feed.marked μ U i l) k‖ ≤ 4128*(s*(D*σ))
  triple : ∀ k l j, veil s k l j * ‖Feed.variation μ V k l j - Feed.variation μ U k l j‖ ≤ D*σ*s

theorem Boundary.turns [IsFiniteMeasure μ] (h : Boundary μ X Y s D σ)
    (hx : Line μ X) (hy : Line μ Y) (hu : bands X = slots s U₀) (hv : bands Y = slots s V)
    (hs : 0 < s) (ht : s ≤ 1/16) (hd : 0 ≤ D) (hσ : 0 ≤ σ) : Turns μ U₀ V s D σ := by
  refine ⟨fun l => (raw_undo hs.le l).trans ?_,?_,?_⟩
  · rw [← hu,← hv]
    exact read_bound hd ((raw_pay hx hy l).trans h.core)
  · intro k hk l
    have hh := read_bound (mul_nonneg hd hσ) ((pulse_pay hx hy l).trans h.pair)
    have he := (angular_change hx hy hs hk l).trans (mul_le_mul_of_nonneg_left h.angle
      (by norm_num))
    rw [hu,hv] at hh he
    exact (undo_pair_change hs.le ht hk hh he).trans_eq (by ring)
  intro k l j
  rw [third_undo,← hu,← hv]
  exact read_bound (by positivity) ((third_pay hx hy k l j).trans h.triple)

end Warm
end Critical.Tangent.Cubic
