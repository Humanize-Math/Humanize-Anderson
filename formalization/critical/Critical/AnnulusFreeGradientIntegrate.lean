import Critical.AnnulusFreeGradientBlend

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance gradientFreeIntegrateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


/-- The factor compensating the pair error is fixed at N^12.
The Hilbert comparison absorbs all powers from the sixteenth moments. -/
theorem ScaledSixteenth.agreement {v : V} (hu : ScaledSixteenth u x (4*κ) r N)
    (hv : ScaledSixteenth v x (4*κ) r N)
    (hn : 2 ≤ N) (hr : 0 < r) (hk : 0 ≤ κ) (hd : ‖u-v‖ ≤ 1/N^100) :
    ScaledEighth ((((1/N^12)⁻¹:ℝ):ℂ) • (u-v)) x (4*(κ/8)) r 1 := by
  obtain ⟨hi,hu⟩ := hu
  obtain ⟨hj,hv⟩ := hv
  have hN : 0 < N := by linarith only [hn]
  let T := N^16/r^2
  let c := (1/N^12)⁻¹
  have ht : 0 < T := by unfold T; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have h₂ : Integrable (fun y => ‖(u-v) y‖^2) ν :=
    (Lp.memLp (u-v)).integrable_norm_pow (p:=2) (by decide)
  have he := blend_ae hk hr ht hc u v x
  have hm : Integrable (fun y => (2^16/T^8) *
      (‖weightedColumn (2*(4*κ)) r x u y‖^16 + ‖weightedColumn (2*(4*κ)) r x v y‖^16)) ν :=
    (hi.add hj).const_mul (2^16/T^8)
  have hb : Integrable (fun y => c^8 * (T^6*‖(u-v) y‖^2 + (2^16/T^8) *
      (‖weightedColumn (2*(4*κ)) r x u y‖^16 + ‖weightedColumn (2*(4*κ)) r x v y‖^16))) ν :=
    ((h₂.const_mul (T^6)).add hm).const_mul (c^8)
  let f := weightedColumn (2*(4*(κ/8))) r x ((c:ℂ) • (u-v))
  have hf : Integrable (fun y => ‖f y‖^8) ν := by
    refine hb.mono' ((Lp.stronglyMeasurable f).norm.pow 8).aestronglyMeasurable ?_
    filter_upwards [he] with y hy
    rw [Real.norm_of_nonneg (by positivity)]
    exact hy
  refine ⟨hf,(integral_mono_ae hf hb he).trans ?_⟩
  rw [integral_const_mul,integral_add (h₂.const_mul _) hm,integral_const_mul,
    integral_const_mul,integral_add hi hj,complexL2_integral_norm_sq]
  refine le_trans ?_ (blend_price hn hr)
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add hu hv) (by positivity))) (by positivity)

end Gauge.Room
end Critical.Shield.Method.Vary
