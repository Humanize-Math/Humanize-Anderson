import Critical.TransitArcScalarFollowing
import Critical.TransitArcScalarReverseDecay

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



def massModel (b : ℝ) := continuum*b

def massTilt (b v : ℝ) (L : Coordinates.Kinetic) :=
  continuum*v - 3/8*trMark L*continuum*b

def massRemainder (u w z : ℝ) := u + w/radiusTime z

theorem continuum_price : |continuum| ≤ 1 := by
  unfold continuum
  rw [abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
  nlinarith only [Real.two_le_pi]

theorem mass_model_price (b : ℝ) : |massModel b| ≤ |b| := by
  rw [massModel,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) continuum_price

theorem mass_tilt_price (hl : ‖L‖ ≤ 1) (b v : ℝ) : |massTilt b v L| ≤ |v| + 2*|b| := by
  refine (abs_sub _ _).trans (add_le_add (mass_model_price v) ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have ht := (trMark_le L).trans (show 4*‖L‖ ≤ 4 by linarith only [hl])
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3/8)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) continuum_price
    (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem trMark_subtract (X Y : Coordinates.Kinetic) :
    trMark (X-Y) = trMark X - trMark Y := by
  simp only [trMark,Pi.sub_apply,Finset.sum_sub_distrib]

def traceForm : Coordinates.Kinetic →L[ℝ] ℝ :=
  let m : Coordinates.Kinetic →ₗ[ℝ] ℝ :=
    { toFun := trMark
      map_add' := by
        intro X Y
        simp only [trMark,Pi.add_apply,Finset.sum_add_distrib]
      map_smul' := by
        intro c X
        simp only [trMark,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum] }
  m.toContinuousLinearMap

variable {F G : ℝ → ℝ} {D : Coordinates.Kinetic} {Q : ℝ → Coordinates.Kinetic}

theorem mass_tilt_deriv (hb : HasDerivAt B β t) (hv : HasDerivAt V₀ ν t)
    (hd : HasDerivAt Q D t) :
    HasDerivAt (fun z => massTilt (B z) (V₀ z) (Q z))
      (massTilt β ν (Q t) - 3/8*trMark D*continuum*(B t)) t := by
  have he : HasDerivAt (fun z => trMark (Q z)) (trMark D) t :=
    traceForm.hasFDerivAt.comp_hasDerivAt t hd
  convert (hv.const_mul continuum).sub (((he.const_mul (3/8)).mul_const continuum).mul hb) using 1
  unfold massTilt
  ring

theorem mass_remainder_deriv (hf : HasDerivAt F d t) (hg : HasDerivAt G e t) :
    HasDerivAt (fun z => massRemainder (F z) (G z) z)
      (d + (e - 2*G t)/radiusTime t) t := by
  have hp := pos t
  convert hf.add (hg.div (radius_deriv t) hp.ne') using 1
  field_simp
  ring

theorem mass_remainder_price {A E : ℝ}
    (hf : |radiusTime t*d - 2*b| ≤ A) (hg : |e| ≤ E) :
    radiusTime t*‖d + (e - 2*b)/radiusTime t‖ ≤ A+E := by
  have hp := pos t
  rw [Real.norm_eq_abs,← abs_of_pos hp,← abs_mul,abs_of_pos hp,mul_add,mul_div_cancel₀ _ hp.ne',show radiusTime t*d+(e-2*b) =
    radiusTime t*d-2*b+e by ring]
  exact (abs_add_le _ _).trans (add_le_add hf hg)

end Critical.Tangent.Cubic.Feed.Scalar
