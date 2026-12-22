import Critical.TransitArcLoopCancel
import Critical.TransitArcLoopProgress
import Critical.TransitArcLoopPrice

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)


open LinearFlow.Meter
local notation "dir" => TwoLoop.Return.Difference.direction

variable {k : I} {d : ℂ} {b : ℂ} {l : I} {D : ℝ}

/-- The even part of the three-point reading is estimated before
integration. The ordinary covariance and its variation have separate
roles in the remaining products. -/
structure Pieces (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (V : Channels Ω)
    (d b : ℂ) (k l : I) (D : ℝ) : Prop where
  small : ‖P μ a t V k + P μ a t V l‖ ≤ 1/8
  cubic : ‖cubicGap μ a t V d k l + cubicGap μ a t V d (-k) l‖ ≤ D/16
  ordinary : ‖plainForce μ a t V k l‖ ≤ D/16
  base : ‖baseForce μ a t V d k l‖ ≤ D/16
  matrix : ‖metricForce μ a t V d b k l‖ ≤ D/16

theorem Pieces.rate (h : Pieces μ a t V d b k l D)
    (he : Aligned μ V d k) (hc : coeff a t (-k) = coeff a t k) (hr : Reflected μ a t V) :
    ‖contrastRate μ a t V d b k l‖ ≤ D/4 + ‖contrast μ a t V d k l‖/4 := by
  rw [he.cancel hc hr]
  have hu : ‖2*(P μ a t V k + P μ a t V l) * contrast μ a t V d k l‖ ≤
      ‖contrast μ a t V d k l‖/4 := by
    rw [norm_mul,norm_mul,Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.small zero_le_two)
      (norm_nonneg _)).trans_eq (by ring)
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add hu h.cubic)) h.ordinary)) h.base))
    h.matrix).trans_eq ?_)
  ring

variable {Y : ℕ → ℝ → Channels Ω} {J F : ℕ → ℝ → Coordinates.Kinetic}
    {N σ r y : ℝ} {i j : ℕ} {tick : ℕ → ℝ}

def contrastPath (μ : Measure Ω) (a : RealAxis.HeatSymbol) (Y : ℕ → ℝ → Channels Ω)
    (J : ℕ → ℝ → Coordinates.Kinetic) (k l : I) (n : ℕ) (u : ℝ) :=
  contrast μ a u (Y n u) (metricSymbol (J n u) k) k l

def contrastVelocity (μ : Measure Ω) (a : RealAxis.HeatSymbol) (Y : ℕ → ℝ → Channels Ω)
    (J F : ℕ → ℝ → Coordinates.Kinetic) (k l : I) (n : ℕ) (u : ℝ) :=
  contrastRate μ a u (Y n u) (metricSymbol (J n u) k) (metricSymbol (F n u) k) k l

structure LoopControl (μ : Measure Ω) (a : RealAxis.HeatSymbol) (Y : ℕ → ℝ → Channels Ω)
    (J F : ℕ → ℝ → Coordinates.Kinetic) (tick : ℕ → ℝ) (i j : ℕ) (r y N σ : ℝ) : Prop where
  start : ∀ p q : Fin 4, ∀ l, ‖contrastPath μ a Y J (dir p q) l i r‖ ≤
    limitAt N (packet N σ) r r l/4
  turns : ∀ p q : Fin 4, ∀ l, relativeJumps tick (contrastPath μ a Y J (dir p q) l) i j
    (fun u => limitAt N (packet N σ) r u l) ≤ 1/4
  terms : Each tick i j r y (fun n u => ∀ p q : Fin 4, ∀ l, let k := dir p q;
    Pieces μ a u (Y n u) (metricSymbol (J n u) k) (metricSymbol (F n u) k) k l
      (limitAt N (packet N σ) r u l))

end Critical.Tangent.Cubic.Feed
