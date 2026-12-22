import Critical.TransitArcScalarMassModel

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

variable {F G : ℕ → ℝ → ℝ} {i j : ℕ}

def corrected (F G : ℕ → ℝ → ℝ) (n : ℕ) (u : ℝ) :=
  massRemainder (F n u) (G n u) u

theorem corrected_fees (tick : ℕ → ℝ) (F G : ℕ → ℝ → ℝ) (i j : ℕ) :
    fees tick (corrected F G) i j ≤ fees tick F i j + jumps tick G i j := by
  rw [fees,fees,jumps,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n hn => ?_
  let t := tick (n+1)
  have ht := pos t
  change radiusTime t*‖(F (n+1) t + G (n+1) t/radiusTime t)-(F n t + G n t/radiusTime t)‖ ≤ _
  rw [add_sub_add_comm,← sub_div]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) ht.le).trans_eq ?_
  rw [mul_add,norm_div,Real.norm_of_nonneg ht.le,mul_div_cancel₀ _ ht.ne']

def Correctable (F G : ℕ → ℝ → ℝ) (tick : ℕ → ℝ) (i j : ℕ) (N r y : ℝ) (p : ℕ) :=
  Each tick i j r y (fun n t => ∃ a b,
    HasDerivAt (F n) a t ∧ HasDerivAt (G n) b t ∧
    |radiusTime t*a - 2*G n t| + |b| ≤ cornerCost N r t p)

theorem Correctable.reverse {p : ℕ} (h : Correctable F G tick i j N r y p)
    (hn : Wide N) (hm : Monotone tick) (hj : y ∈ Icc (tick j) (tick (j+1)))
    (hf : fees tick F i j ≤ 1/(H)^(p+100))
    (hg : jumps tick G i j ≤ 1/(H)^(p+100)) :
    Each tick i j r y (fun n t =>
      |radiusTime t*F n t + G n t| ≤
        Real.exp (2*(t-y))*|radiusTime y*F j y + G j y| + 3*cornerCost N r t p) := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 0 < H := by linarith only [hn.2.1]
  let R := corrected F G
  let D := fun n => deriv (R n)
  have hd : Each tick i j r y (fun n t => HasDerivAt (R n) (D n t) t ∧
      radiusTime t*‖D n t‖ ≤ cornerCost N r t p) := by
    intro n hₙ t ht hu
    obtain ⟨a,b,ha,hb,hc⟩ := h n hₙ t ht hu
    have he := mass_remainder_deriv ha hb
    have heq : D n t = a + (b-2*G n t)/radiusTime t := he.deriv
    rw [heq]
    exact ⟨he,(mass_remainder_price le_rfl le_rfl).trans hc⟩
  have he (n : ℕ) (u : ℝ) :
      |radiusTime u*F n u + G n u| = radiusTime u*‖R n u‖ := by
    rw [Real.norm_eq_abs,← abs_of_pos (pos u),← abs_mul]
    unfold R corrected massRemainder
    rw [mul_add,mul_div_cancel₀ _ (pos u).ne',abs_of_pos (pos u)]
  have hb := reverse_decay (Y:=R) (F:=D) hm hj
    (by positivity : 0 ≤ 1/(H)^p*(1/N)) (by positivity : 0 ≤ 1/(H)^p)
    (fun n hn u hu hv => (hd n hn u hu hv).1) (fun n hn u hu hv => by
      dsimp only
      rw [← mul_add];exact (hd n hn u hu hv).2)
  intro n hₙ t ht hu
  rw [he,he]
  have hu₀ := corner_unit hn (le_refl (p+100)) r t
  have hf₀ := (corrected_fees tick F G i j).trans (add_le_add (hf.trans hu₀) (hg.trans hu₀))
  have hd₀ := hb n hₙ t ht hu
  dsimp only at hd₀
  rw [← mul_add] at hd₀
  change _ ≤ _ + _ + cornerCost N r t p/2 at hd₀
  unfold R at hd₀ ⊢
  linarith only [hd₀,hf₀,corner_pos hn r t p]

end Critical.Tangent.Cubic.Feed.Scalar
