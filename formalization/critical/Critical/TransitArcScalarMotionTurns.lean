import Critical.TransitArcScalarMotionPrice
import Critical.TransitArcScalarDirectionFee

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


open Set
variable {tick : ℕ → ℝ} {a₀ m : ℕ} {y f : ℝ} {U : ℕ → ℝ → Channels Ω}
variable {Q : ℕ → ℝ → Coordinates.Kinetic}

theorem moving_change (hn : Wide N) (hs : 0 < σ)
    (hb : |base μ V| ≤ 1/(H)^99) (X Y : Coordinates.Kinetic) (k : I) :
    ‖markedRemainder μ V σ t X k - markedRemainder μ V σ t Y k‖ ≤
      (σ/(H)^197)*‖X-Y‖*weight (radiusTime t) k := by
  rw [markedRemainder,markedRemainder,sub_sub_sub_cancel_left,← mul_sub,← Complex.ofReal_sub,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le,Complex.norm_real,Real.norm_eq_abs,
    templateMark,templateMark,add_sub_add_left_eq_sub,← mul_sub,← insertion_difference]
  refine (mul_le_mul_of_nonneg_left (insertion_price hn (pos t) hb (Y-X) k) hs.le).trans_eq ?_
  rw [norm_sub_rev]
  ring

theorem Directions.turns (g : Directions Q tick a₀ m N r y)
    (h : Comparison μ U tick a₀ m N σ r y f) (k : I) :
    WeightChanges (fun n t => markedRemainder μ (U n t) σ t (Q n t) k)
      tick a₀ m (directionFee Q tick N σ f) k := by
  intro n hn
  let t := tick (n+1)
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hn
  have hz : t ∈ Icc r y :=
    ⟨h.first.2.trans (h.mono (Nat.succ_le_succ hl)),(h.mono hu).trans h.last.1⟩
  have hL := g.small (n+1) ⟨hl.trans (Nat.le_succ n),hu⟩ _
    (left_mem_Icc.mpr (h.mono (Nat.le_succ (n+1)))) hz
  have hb := (h.size n ⟨hl,hu.le⟩ _
    (right_mem_Icc.mpr (h.mono (Nat.le_succ n))) hz).1
  have h₀ := (h.turns hL k).2 n hn
  have h₁ := moving_change (t:=t) h.wide h.positive hb (Q (n+1) t) (Q n t) k
  dsimp only [directionFee]
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (markedRemainder μ (U n t) σ t (Q (n+1) t) k) _).trans (add_le_add h₀ h₁)

end Critical.Tangent.Cubic.Feed.Scalar
