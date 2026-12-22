import Critical.TransitArcScalarReadOne
import Critical.TransitArcScalarMeanInterior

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


open Warm (shade shade_pos shade_le)
open TwoLoop.Return.Difference.Fourth (remainder)
open Set
variable {tick : ℕ → ℝ} {i j : ℕ} {U : ℕ → ℝ → Channels Ω} {f u y : ℝ} {k : I}

theorem RealMean.column (h : RealMean μ V)
    (ht : Ordered.tiers μ V (H) (1/Real.sqrt N) (duoScale N σ) r t)
    (hp : ‖Match.project (paired μ V)‖ ≤ (H)^14*σ)
    (hm : Warm.MeasuredMean μ V (radiusTime t) N σ) :
    MeanColumn (paired μ V) (radiusTime t) N σ := by
  refine ⟨read_one h ht,hp,?_⟩
  intro k hk
  have he := (hm k hk).2
  rw [h k,h 0,← Complex.ofReal_sub,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs] at he
  change radiusTime t*|paired μ V k - paired μ V 0 -
    -metricSymbol (Match.project (paired μ V)) k| ≤ _
  rw [sub_neg_eq_add]
  exact he

theorem RealMean.inside (h : RealMean μ V) (hL : Match.project (paired μ V) = σ • L)
    (k : I) :
    ‖Feed.B μ V k + (σ:ℂ)*metricSymbol L k‖ =
      |paired μ V k + metricSymbol (Match.project (paired μ V)) k| := by
  rw [h k,hL,symbol_scale,← Complex.ofReal_mul,← Complex.ofReal_add,Complex.norm_real,
    Real.norm_eq_abs]

theorem real_turn {D : ℝ} {l : ℕ} (h : RealMean μ (U l (tick (l+1))))
    (h' : RealMean μ (U (l+1) (tick (l+1))))
    (hs : ∀ k : I,
      let p := fun _ : Fin 1 => k
      let z := tick (l+1)
      let Y := Ordered.marked μ U p p
      Ordered.tube (radiusTime z) p p * ‖Y (l+1) z - Y l z‖ ≤
        Ordered.width (radiusTime z) (Fintype.card (Fin 1))*D) :
    TurnAt (fun n y => paired μ (U n y)) tick D l := by
  intro k
  have he := hs k
  dsimp only [Ordered.marked] at he
  rw [tube_one,marked_one,marked_one,h k,h' k,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,Fintype.card_fin,width_one (pos _)] at he
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left he (pos _).le).trans_eq (by
    have := pos (tick (l+1))
    field_simp)

end Critical.Tangent.Cubic.Feed.Scalar
