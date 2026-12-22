import Critical.TransitArcScalarMeanRecent
import Critical.TransitArcScalarReadPairs
import PAM4D.StochasticBareMassPath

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


open Warm (leg shade shade_pos)
open TwoLoop.Return.Difference.Fourth (even_apply)
open Ordered (tube width linear markedAt tiers)

def RealMean (μ : Measure Ω) (V : Channels Ω) : Prop :=
  ∀ k, Feed.B μ V k = (paired μ V k:ℂ)

theorem real_mean (h₁ : ∀ k, conj (Feed.B μ V k) = Feed.B μ V k)
    (h₂ : ∀ k, Feed.B μ V (-k) = Feed.B μ V k) : RealMean μ V := by
  intro k
  have he : paired μ V k = (Feed.B μ V k).re := by
    rw [paired,even_apply]
    change ((Feed.B μ V k).re + (Feed.B μ V (-k)).re)/2 = _
    rw [h₂]
    ring
  rw [he]
  exact (Complex.conj_eq_iff_re.mp (h₁ k)).symm

theorem marked_one (μ : Measure Ω) (V : Channels Ω) (k : I) :
    linear μ (Ordered.nodes V (fun _ : Fin 1 => k) (fun _ => k)) = Feed.B μ V k := by
  rw [linear,Fin.sum_univ_one,markedAt,uvOrderedCumulant_fin_one]
  simp only [if_pos rfl]
  rfl

theorem tube_one (s : ℝ) (k : I) :
    tube s (fun _ : Fin 1 => k) (fun _ => k) = shade s k := by
  rw [tube,Fin.prod_univ_one,shade,sq]

theorem width_one (hs : 0 < s) : width s 1 = 1/s := by
  unfold width
  field_simp
  ring

theorem read_one (h : RealMean μ V)
    (ht : tiers μ V (H) (1/Real.sqrt N) (duoScale N σ) r t) (k : I) :
    shade (radiusTime t) k * (radiusTime t * |paired μ V k|) ≤ (H)^11*σ := by
  have he := (ht.read (α:=Fin 1) (by decide) (by decide) (fun _ => k) (fun _ => k)).2
  have hp := pos t
  have hc : Ordered.factor (H) (1/Real.sqrt N) r t 1 = 1 := by
    rw [Ordered.factor,if_neg (by decide)]
  rw [tube_one,marked_one,h k,Complex.norm_real,Real.norm_eq_abs,Fintype.card_fin,
    width_one hp,hc,Nat.sub_self,pow_zero,mul_one,mul_one,duoScale] at he
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left he hp.le).trans_eq (by field_simp;ring)

end Critical.Tangent.Cubic.Feed.Scalar
