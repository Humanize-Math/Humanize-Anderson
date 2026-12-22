import Critical.AnnulusFreeGradientDualBlend
import Critical.AnnulusFreeGradientOscillation

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance gradientFreeDualIntegrationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Room
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {i k : ℕ} (h : s.Room w)
  {z : ℕ → Ω} {r b C : ℝ}
local notation "ν" => (volume : Measure UnitTorus)


open Spatial.Fourth Tangent.FreeSum
local notation "V" => UnitTorusL2
variable {κ t U T : ℝ} {a : Contact (ℕ → Ω) β} {ht : 0 < t} {z' : ℕ → Ω}

variable {x : UnitTorus} {u : V} {Z : ℝ}


theorem ScaledSixteenth.agreement_unweighted {v : V} (hu : ScaledSixteenth u x 0 r N)
    (hv : ScaledSixteenth v x 0 r N) (hn : 2 ≤ N) (hr : 0 < r) (hk : 0 ≤ κ)
    (hu' : ‖weightedColumn (16*κ) r x u‖ ≤ N)
    (hv' : ‖weightedColumn (16*κ) r x v‖ ≤ N)
    (hd : ‖u-v‖ ≤ 1/N^220) :
    ScaledEighth ((((1/N^12)⁻¹:ℝ):ℂ) • (u-v)) x (4*(κ/8)) r 1 := by
  obtain ⟨hi,hu⟩ := hu
  obtain ⟨hj,hv⟩ := hv
  have hN : 0 < N := by linarith only [hn]
  let T := N^16/r^2
  let c := (1/N^12)⁻¹
  have ht : 0 < T := by unfold T; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hL : 0 < N^220 := by positivity
  have hs (g : V) : Integrable (fun y => ‖g y‖^2) ν :=
    (Lp.memLp g).integrable_norm_pow (p:=2) (by decide)
  let U := weightedColumn (16*κ) r x u
  let V' := weightedColumn (16*κ) r x v
  have h₂ : Integrable (fun y => (1/N^220)*(‖U y‖^2 + ‖V' y‖^2)) ν :=
    ((hs U).add (hs V')).const_mul _
  have h₃ : Integrable (fun y => N^220*‖(u-v) y‖^2 + (1/N^220)*(‖U y‖^2 + ‖V' y‖^2)) ν :=
    ((hs _).const_mul _).add h₂
  have h₄ : (∫ y, N^220*‖(u-v) y‖^2 + (1/N^220)*(‖U y‖^2 + ‖V' y‖^2) ∂ν) ≤
      (1/N^100)^2 := by
    rw [integral_add ((hs _).const_mul _) h₂,integral_const_mul,integral_const_mul,
      integral_add (hs U) (hs V'),complexL2_integral_norm_sq,
      complexL2_integral_norm_sq,complexL2_integral_norm_sq]
    exact (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) hL.le)
      (mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hu' 2)
        (pow_le_pow_left₀ (norm_nonneg _) hv' 2)) (by positivity))).trans (dual_price hn)
  have he := dual_ae hk hr ht hc hL u v x
  have hm : Integrable (fun y => (2^16/T^8) *
      (‖weightedColumn (2*0) r x u y‖^16 + ‖weightedColumn (2*0) r x v y‖^16)) ν :=
    (hi.add hj).const_mul (2^16/T^8)
  have hb : Integrable (fun y => c^8 * (T^6*(N^220*‖(u-v) y‖^2 +
      (1/N^220)*(‖U y‖^2 + ‖V' y‖^2)) + (2^16/T^8) *
      (‖weightedColumn (2*0) r x u y‖^16 + ‖weightedColumn (2*0) r x v y‖^16))) ν :=
    ((h₃.const_mul (T^6)).add hm).const_mul (c^8)
  let f := weightedColumn (2*(4*(κ/8))) r x ((c:ℂ) • (u-v))
  have hf : Integrable (fun y => ‖f y‖^8) ν := by
    refine hb.mono' ((Lp.stronglyMeasurable f).norm.pow 8).aestronglyMeasurable ?_
    filter_upwards [he] with y hy
    rw [Real.norm_of_nonneg (by positivity)]
    exact hy
  refine ⟨hf,(integral_mono_ae hf hb he).trans ?_⟩
  rw [integral_const_mul,integral_add (h₃.const_mul _) hm,integral_const_mul,
    integral_const_mul,integral_add hi hj]
  refine le_trans ?_ (blend_price hn hr)
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₄ (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add hu hv) (by positivity))) (by positivity)

end Gauge.Room
end Critical.Shield.Method.Vary
