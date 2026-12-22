import Critical.TransitArcScalarSixBound
import Critical.TransitArcScalarDefect
import Critical.TransitArcScalarMismatch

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


open Warm (shade shade_pos)

def ordinaryField (μ : Measure Ω) (V : Channels Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (k : I) :=
  4*(coeff a t 0*Z μ V 0)+2*(coeff a t k*Z μ V k)

def kineticField (s σ : ℝ) (L : Coordinates.Kinetic) (k : I) :=
  2*(main s k:ℂ)*σ*metricSymbol L k

def linearField (μ : Measure Ω) (V : Channels Ω) (a : RealAxis.HeatSymbol)
    (t σ : ℝ) (L : Coordinates.Kinetic) (k : I) :=
  4*(coeff a t 0*Feed.B μ V 0)+2*(coeff a t k*Feed.B μ V k)+kineticField (radiusTime t) σ L k

theorem kinetic_norm (hs : 0 ≤ σ) (hu : 0 < s) (hl : ‖L‖ ≤ 1) (k : I) :
    ‖kineticField s σ L k‖ ≤ 16*σ := by
  simp only [kineticField,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs,
    Complex.norm_ofNat]
  have he := metric_main hu hl k
  rw [abs_mul] at he
  linarith only [mul_le_mul_of_nonneg_right he hs]

theorem fields_eq (μ : Measure Ω) (V : Channels Ω) (a : RealAxis.HeatSymbol)
    (t σ : ℝ) (L : Coordinates.Kinetic) (k : I) :
    let s := radiusTime t
    let x := threeMeans μ V a t k
    let y := kineticPart s (base μ V) σ L k
    let z := ordinaryField μ V a t k
    let q := linearField μ V a t σ L k
    x.1 - y.1 = z * triangle μ V 0 0 k ∧
    x.2 - y.2 = z * variation μ V 0 0 k + q * triangle μ V 0 0 k -
      kineticField s σ L k * plainRemainder μ V t k := by
  intro s x y z q
  simp only [x,y,z,q,threeMeans,ordinaryField,linearField,kineticField,
    kineticPart,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    cross,plainRemainder]
  change _ * (triangle μ V 0 0 k * Z μ V 0) + _ * (triangle μ V 0 0 k * Z μ V k) -
    (0:ℂ) = _ ∧
    _ * (variation μ V 0 0 k * Z μ V 0 + triangle μ V 0 0 k * Feed.B μ V 0) +
    _ * (variation μ V 0 0 k * Z μ V k + triangle μ V 0 0 k * Feed.B μ V k) - _ = _
  unfold s
  constructor <;> ring

theorem apply_shade {C : ℝ} {w : ℂ} {k : I}
    (h : shade (radiusTime t) k * (radiusTime t * ‖w‖) ≤ C)
    (a : RealAxis.HeatSymbol) : ‖coeff a t k * w‖ ≤ 2*C := by
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (heat_shade a t k) (norm_nonneg _)).trans ?_
  linarith only [h]

end Critical.Tangent.Cubic.Feed.Scalar
