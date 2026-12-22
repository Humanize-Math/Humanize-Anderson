import Critical.TransitArcScalarFollowing
import Critical.TransitArcScalarReadOne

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

open Ordered (Jumps tube width)
local notation "zeroSlot" => (fun _ : Fin 1 => (0:I))

def massPlain (μ : Measure Ω) (U : ℕ → ℝ → Channels Ω) (n : ℕ) (u : ℝ) :=
  (Z μ (U n u) 0).re

def massLinear (μ : Measure Ω) (U : ℕ → ℝ → Channels Ω) (σ : ℝ) (n : ℕ) (u : ℝ) :=
  (Feed.B μ (U n u) 0).re/σ

theorem raw_one (μ : Measure Ω) (V : Channels Ω) (k : I) :
    Ordered.raw μ (Ordered.nodes V (fun _ : Fin 1 => k) (fun _ => k)) = Z μ V k := by
  rw [Ordered.raw,uvOrderedCumulant_fin_one]
  rfl

theorem small_fees (hn : Wide N) (hf : Ordered.Tiny f N)
    (hc : ((Finset.Ico a₀ m).card:ℝ) ≤ N^2/8) :
    ∑ _n ∈ Finset.Ico a₀ m, (Real.exp (-f*N/64)+256/N^9) ≤ 1/(H)^200 := by
  have hp := zero_lt_one.trans_le hn.1
  have ha := third_fees hn zero_lt_one hf hc (by decide : 100 ≤ 122)
  simp only [mul_one] at ha
  refine ha.trans_eq ?_
  rw [one_div_mul_one_div,show (H)^200 = (H)^100*(H)^100 by rw [← pow_add],hundred hp]

theorem mass_fee {X : ℕ → ℝ → ℂ}
    (hn : Wide N) (hs : 0 < σ) (hf : Ordered.Tiny f N)
    (hc : ((Finset.Ico a₀ m).card:ℝ) ≤ N^2/8)
    (h : Jumps zeroSlot zeroSlot tick X a₀ m (fun _ => Real.exp (-f*N/64)*σ)) :
    fees tick (fun n t => (X n t).re/σ) a₀ m ≤ 1/(H)^200 := by
  have hp := zero_lt_one.trans_le hn.1
  refine le_trans (Finset.sum_le_sum ?_) (small_fees hn hf hc)
  intro n hn'
  let t := tick (n+1)
  have he := h n hn'
  have hu : Warm.shade (radiusTime t) 0 = 1 := by
    simp [Warm.shade,Warm.leg,frequency,squareSum,periodicFrequency,gridPoint]
  dsimp only at he
  rw [tube_one,hu,one_mul,Fintype.card_fin,width_one (pos t)] at he
  rw [← sub_div,Real.norm_eq_abs,abs_div,abs_of_pos hs,← Complex.sub_re]
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity : 0 ≤ 256/N^9))
  have hz := pos t
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    ((Complex.abs_re_le_norm _).trans he) hs.le) hz.le).trans_eq ?_
  field_simp
  ring

theorem mass_fees (hn : Wide N) (hs : 0 < σ) (hf : Ordered.Tiny f N)
    (hc : ((Finset.Ico a₀ m).card:ℝ) ≤ N^2/8)
    (h : Jumps zeroSlot zeroSlot tick (Ordered.basic μ U zeroSlot zeroSlot)
        a₀ m (fun _ => Real.exp (-f*N/64)) ∧
      Jumps zeroSlot zeroSlot tick (Ordered.marked μ U zeroSlot zeroSlot)
        a₀ m (fun _ => Real.exp (-f*N/64)*σ)) :
    fees tick (massPlain μ U) a₀ m ≤ 1/(H)^200 ∧
      fees tick (massLinear μ U σ) a₀ m ≤ 1/(H)^200 := by
  constructor
  · have hh := mass_fee (X:=Ordered.basic μ U zeroSlot zeroSlot)
      hn zero_lt_one hf hc (by simpa only [mul_one] using h.1)
    simpa only [Ordered.basic,raw_one,div_one,massPlain] using hh
  simpa only [Ordered.marked,marked_one,massLinear] using mass_fee hn hs hf hc h.2

end Critical.Tangent.Cubic.Feed.Scalar
