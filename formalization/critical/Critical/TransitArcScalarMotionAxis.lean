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

variable {F G : ℕ → ℝ → I → ℝ}

def unitAxis (F : ℕ → ℝ → I → ℝ) (σ : ℝ) (n : ℕ) (t : ℝ) : Coordinates.Kinetic :=
  σ⁻¹ • Match.project (F n t)

theorem axis_scale (hs : 0 < σ) (F : ℕ → ℝ → I → ℝ) (n : ℕ) (t : ℝ) :
    Match.project (F n t) = σ • unitAxis F σ n t := by
  rw [unitAxis,smul_smul,mul_inv_cancel₀ hs.ne',one_smul]

theorem MeanTravel.directions (h : MeanTravel F G tick a₀ m N σ r y f)
    (hs : 0 < σ)
    (hb : Each tick a₀ m r y (fun n t => ‖Match.project (F n t)‖ ≤ σ)) :
    Directions (unitAxis F σ) tick a₀ m N r y := by
  have hn := Real.norm_of_nonneg (inv_nonneg.mpr hs.le)
  constructor
  · intro n hₙ z hz hu
    rw [unitAxis,norm_smul,hn,inv_mul_le_iff₀ hs,mul_one]
    exact hb n hₙ z hz hu
  · intro n hₙ z hz hu
    obtain ⟨hd,hg⟩ := h.speeds n hₙ z hz hu
    have hh := Cubic.projected_deriv (U:=F n) hd
    refine ⟨σ⁻¹ • Match.project (G n z),hh.const_smul σ⁻¹,?_⟩
    rw [norm_smul,hn,inv_mul_le_iff₀ hs,← mul_div_assoc,mul_one]
    exact hg.1
  have he : jumps tick (unitAxis F σ) a₀ m =
      σ⁻¹ * jumps tick (fun n z => Match.project (F n z)) a₀ m := by
    rw [jumps,jumps,Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [unitAxis,unitAxis,← smul_sub,norm_smul,hn]
  rw [he,inv_mul_le_iff₀ hs,← mul_div_assoc,mul_one]
  exact h.moves

end Critical.Tangent.Cubic.Feed.Scalar
