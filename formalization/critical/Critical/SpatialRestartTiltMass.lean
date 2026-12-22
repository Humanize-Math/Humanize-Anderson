import Critical.SpatialRestartTiltPath
import Critical.TransitArcScalarLinks

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 550000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℕ → ℝ → Channels Ω}
variable {K N σ d e r s u : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)
open LinearFlow.Meter (metricSymbol)
open Warm (leg shade shade_pos)
local notation "I" => Grid 4
local notation "H" => Origin.root N
variable {k i j l : I}

namespace Drift
open LinearFlow.Meter.Trace
open Shield.Alarm.Mass (continuum scalarTrace heat_sum)
variable {b v : ℝ}

def amplitude (s : ℝ) := 2*(s^2*scalarTrace s)

def traceLine (s : ℝ) (L : Coordinates.Kinetic) := ∑' k, oneLink L s k

def direction (b v : ℝ) (L : Coordinates.Kinetic) :=
  2*continuum*v - 3/4*trMark L*continuum*b

def amplitudeMark (s b v : ℝ) (L : Coordinates.Kinetic) :=
  amplitude s*v-2*traceLine s L*b

theorem plain_law (hs : 0 < s) :
    HasSum (fun k => s*main s k) (amplitude s) := by
  have he : HasSum (fun k => freeHeatSymbol s (massiveFrequency 1 k)) (scalarTrace s) :=
    (heat_sum hs 1).hasSum
  rw [amplitude,← mul_assoc]
  refine (he.mul_left (2*s^2)).congr_fun fun k => ?_
  unfold main
  ring

theorem amplitude_law (hs : 0 < s) (b : ℝ) :
    HasSum (fun k => (s:ℂ)*(main s k:ℂ)*b) ((amplitude s*b:ℝ):ℂ) := by
  exact (Complex.hasSum_ofReal.mpr ((plain_law hs).mul_right b)).congr_fun fun k => by
    push_cast
    rfl

theorem marked_law (hs : 0 < s) (hu : s ≤ 1/12)
    (b v σ : ℝ) (L : Coordinates.Kinetic) :
    HasSum (fun k => (s:ℂ)*(main s k:ℂ)*(shifted s b v σ L k).2)
      ((σ*amplitudeMark s b v L:ℝ):ℂ) := by
  have he := ((plain_law hs).mul_right v).sub
    (((oneLink_rate L hs hu).1.hasSum.mul_left 2).mul_right b)
  refine (Complex.hasSum_ofReal.mpr (he.mul_left σ)).congr_fun fun k => ?_
  simp only [oneLink,main,shifted,central,tiltAt]
  push_cast
  ring

theorem amplitude_rate (hs : 0 < s) (hu : s ≤ 1) (b : ℝ) :
    |amplitude s*b - 2*continuum*b| ≤ 2*traceCost*s*|b| := by
  rw [amplitude,← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (trace_rate hs hu)
    zero_le_two).trans_eq (mul_assoc _ _ _).symm) (abs_nonneg _)

theorem direction_rate (hs : 0 < s) (hu : s ≤ 1/12) (hl : ‖L‖ ≤ 1)
    (b v : ℝ) :
    |amplitudeMark s b v L - direction b v L| ≤
      2*traceCost*s*|v| + 8*spreadCost*Real.sqrt s*|b| := by
  rw [show amplitudeMark s b v L - direction b v L =
    amplitude s*v-2*continuum*v - 2*((traceLine s L - 3/8*trMark L*continuum)*b) by
      unfold amplitudeMark direction;ring]
  refine (abs_sub _ _).trans (add_le_add (amplitude_rate hs (hu.trans (by norm_num)) v) ?_)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,← mul_assoc]
  have hc := spreadCost_pos
  have hw := (oneLink_rate L hs hu).2.trans
    (mul_le_of_le_one_right (by positivity) hl)
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hw
    zero_le_two).trans_eq (by ring)) (abs_nonneg _)

theorem single {w v p q : ℂ} {s : ℝ} (hs : 0 < s) (k : I)
    (hd : shade s k*‖w-v‖ ≤ d) (he : ‖v‖ ≤ e) :
    ‖(s:ℂ)*(p*w)-(s:ℂ)*q*v‖ ≤ ‖p‖ * weight s k * d + ‖p-q‖*s*e := by
  have h₀ : s * ‖w-v‖ ≤ weight s k*d := by
    refine (mul_le_mul_of_nonneg_right (Warm.shade_weight hs.le k)
      (norm_nonneg _)).trans ?_
    rw [mul_comm (shade _ _),mul_assoc]
    exact mul_le_mul_of_nonneg_left hd (weight_pos hs _).le
  rw [show (s:ℂ)*(p*w)-(s:ℂ)*q*v=p*((s:ℂ)*(w-v))+(p-q)*(s:ℂ)*v by ring]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le]
  rw [mul_assoc ‖p‖]
  exact add_le_add (mul_le_mul_of_nonneg_left h₀ (norm_nonneg _))
    (mul_le_mul_of_nonneg_left he (by positivity))

theorem replace {D : ℝ} {F G : I → ℂ} {X Y : ℂ}
    (h : NearHeat a D) (hD : 0 ≤ D) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hf : HasSum (fun k => coeff a t k * F k) X)
    (hg : HasSum (fun k => (radiusTime t:ℂ) * (main (radiusTime t) k:ℂ) * G k) Y)
    (hf' : ∀ k, shade (radiusTime t) k*‖F k-G k‖ ≤ d) (hg' : ∀ k, ‖G k‖ ≤ e) :
    ‖(radiusTime t:ℂ)*X - Y‖ ≤ 128*Stay.traceMass*d + D*(256*Stay.traceMass)*e := by
  have ht := ((hf.mul_left (radiusTime t:ℂ)).sub hg)
  refine le_of_tendsto ht.norm (.of_forall fun T => ?_)
  have hc : ∑ i ∈ T, ‖coeff a t i‖ * weight (radiusTime t) i ≤ 128*Stay.traceMass :=
    ((connector_trace a t).1.sum_le_tsum T
      (fun i _ => mul_nonneg (norm_nonneg _) (weight_pos (pos _) i).le)).trans (connector_trace a t).2
  refine (norm_sum_le _ _).trans (le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hc hd)
    (mul_le_mul_of_nonneg_right (h.total hD t T) he)))
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => single (pos t) k (hf' k) (hg' k)

end Drift
end Critical.Tangent.Cubic.Feed.Scalar

