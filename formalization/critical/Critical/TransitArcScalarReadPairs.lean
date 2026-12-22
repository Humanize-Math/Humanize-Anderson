import Critical.SpatialRestartTiltSpec
import Critical.TransitArcScalarPayments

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


open Warm (leg shade)
open Ordered (tiers raw_two linear_two width factor tube)

def PairCapAt (N σ p : ℝ) (X : Column) :=
  p*‖X.1‖ ≤ 1/(Origin.root N)^99 ∧ p*‖X.2‖ ≤ σ*(1/(Origin.root N)^39)

theorem read_second (hn : Wide N)
    (ht : tiers μ V (H) (1/Real.sqrt N) (duoScale N σ) r t)
    (k l i j : I) :
    PairCapAt N σ (leg (radiusTime t) k * leg (radiusTime t) l *
      (leg (radiusTime t) i * leg (radiusTime t) j)) (secondColumn μ (V k l) (V i j)) := by
  have he := ht.read (α:=Fin 2) (by decide) (by decide) ![k,i] ![l,j]
  have hw : width (radiusTime t) 2 = 1 := by
    unfold width
    exact div_self (pow_ne_zero _ (pos t).ne')
  have hc : Ordered.factor (H) (1/Real.sqrt N) r t 2 = 1 := by
    rw [Ordered.factor,if_neg (by decide)]
  have hp := zero_lt_one.trans_le hn.1
  have hh : 0 < H := by linarith only [hn.2.1]
  have hu : 1/Real.sqrt N = 1/(H)^50 := by
    unfold Origin.root
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hp.le]
    norm_num
  have h₀ : (H)*(1/Real.sqrt N)^2 = 1/(H)^99 := by
    rw [hu]
    field_simp
    ring
  have h₁ : (H)*duoScale N σ*(1/Real.sqrt N) = σ*(1/(H)^39) := by
    rw [hu,duoScale]
    field_simp
    ring
  simp only [tube,Fin.prod_univ_two,raw_two,linear_two,Fintype.card_fin,hw,hc,
    one_mul,mul_one,show (2:ℕ)-1=1 from rfl,pow_one,h₀,h₁] at he
  exact he

theorem read_pairs (hn : Wide N)
    (ht : tiers μ V (H) (1/Real.sqrt N) (duoScale N σ) r t) (k : I) :
    let p := shade (radiusTime t) k
    PairCapAt N σ 1 (line μ V 0 0) ∧
    PairCapAt N σ p (line μ V 0 k) ∧ PairCapAt N σ p (leftPair μ V k) ∧
    PairCapAt N σ p (rightPair μ V k) ∧ PairCapAt N σ p (offsetPair μ V k) := by
  have hk : leg (radiusTime t) (-k) = leg (radiusTime t) k := by
    have hh : frequency (-k) = frequency k := by
      unfold frequency
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [periodicFrequency,gridPoint,Pi.neg_apply]
      push_cast
      ring
    rw [leg,leg,hh]
  have h₀ : leg (radiusTime t) 0 = 1 := by simp [leg,frequency]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [h₀,one_mul] using read_second hn ht 0 0 0 0
  · simpa only [h₀,mul_one,one_mul,shade,sq] using read_second hn ht 0 k k 0
  · simpa only [h₀,hk,one_mul,shade,sq] using read_second hn ht 0 k 0 (-k)
  · simpa only [h₀,hk,mul_one,shade,sq] using read_second hn ht k 0 (-k) 0
  simpa only [h₀,one_mul,shade,sq] using read_second hn ht 0 0 k k

end Critical.Tangent.Cubic.Feed.Scalar
