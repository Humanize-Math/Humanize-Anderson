import Critical.AnnulusFreeGradientScaled
import Critical.AnnulusFreeGradientTwinFourthNumbers

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance gradientTwinFourthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Spatial.Fourth
local notation "V" => UnitTorusL2
variable {κ t U T : ℝ} {a : Contact (ℕ → Ω) β} {ht : 0 < t} {z' : ℕ → Ω}

variable {x : UnitTorus} {u : V} {Z : ℝ}

variable {v : V}


variable {c : ℝ}

private theorem twin_fourth_ae (hk : 0 ≤ κ) (hr : 0 < r) (hc : 1 ≤ c) (u v : V)
    (x : UnitTorus) :
    ∀ᵐ y ∂ν, ‖weightedColumn κ r x ((c:ℂ) • (u-v)) y‖^4 ≤
      c^8*‖(u-v) y‖^2 + 2^8 * (‖weightedColumn (2*κ) r x u y‖^8 +
        ‖weightedColumn (2*κ) r x v y‖^8) := by
  filter_upwards [torusMultiplication_coe (Spatial.Fourth.radial κ r x) ((c:ℂ) • (u-v)),
    torusMultiplication_coe (Spatial.Fourth.radial (2*κ) r x) u,
    torusMultiplication_coe (Spatial.Fourth.radial (2*κ) r x) v,
    Lp.coeFn_smul (c:ℂ) (u-v),Lp.coeFn_sub u v] with y h h₁ h₂ hs hd
  unfold weightedColumn
  rw [h,h₁,h₂,hs,hd]
  have hc' := zero_le_one.trans hc
  simp only [Spatial.Fourth.radial,ContinuousMap.coe_mk,Pi.smul_apply,hd,Pi.sub_apply,norm_mul,
    norm_smul,Complex.norm_real,Real.norm_of_nonneg hc',Real.norm_of_nonneg (Real.exp_pos _).le]
  let a := Real.exp (3*κ*(dist y x/r))
  have ha : 1 ≤ a := Real.one_le_exp_iff.mpr (by positivity)
  have he : Real.exp (3*(2*κ)*(dist y x/r)) = a^2 := by
    unfold a
    rw [sq,← Real.exp_add]
    congr 1
    ring
  rw [he]
  exact twin_fourth_numbers ha hc (norm_nonneg _) (norm_sub_le (u y) (v y))

theorem twin_fourth (hk : 0 ≤ κ) (hr : 0 < r) (hc : 1 ≤ c)
    (hu : Integrable (fun y => ‖weightedColumn (2*κ) r x u y‖^8) ν)
    (hv : Integrable (fun y => ‖weightedColumn (2*κ) r x v y‖^8) ν)
    (hu' : (∫ y, ‖weightedColumn (2*κ) r x u y‖^8 ∂ν) ≤ T)
    (hv' : (∫ y, ‖weightedColumn (2*κ) r x v y‖^8 ∂ν) ≤ T)
    (hd : c^4*‖u-v‖ ≤ U) :
    Cost (weightedColumn κ r x ((c:ℂ) • (u-v))) (U^2+2^8*(T+T)) := by
  have h₂ : Integrable (fun y => ‖(u-v) y‖^2) ν :=
    (Lp.memLp (u-v)).integrable_norm_pow (p:=2) (by decide)
  have h₃ : Integrable (fun y => 2^8 *
      (‖weightedColumn (2*κ) r x u y‖^8 + ‖weightedColumn (2*κ) r x v y‖^8)) ν :=
    (hu.add hv).const_mul _
  have hi : Integrable (fun y => c^8*‖(u-v) y‖^2 + 2^8 *
      (‖weightedColumn (2*κ) r x u y‖^8 + ‖weightedColumn (2*κ) r x v y‖^8)) ν :=
    (h₂.const_mul _).add h₃
  have he := twin_fourth_ae hk hr hc u v x
  let f := weightedColumn κ r x ((c:ℂ) • (u-v))
  have hf : Integrable (fun y => ‖f y‖^4) ν := by
    refine hi.mono' ((Lp.stronglyMeasurable f).norm.pow 4).aestronglyMeasurable ?_
    filter_upwards [he] with y hy
    rw [Real.norm_of_nonneg (by positivity)]
    exact hy
  refine ⟨hf,(integral_mono_ae hf hi he).trans ?_⟩
  rw [integral_add (h₂.const_mul _) h₃,
    integral_const_mul,integral_const_mul,integral_add hu hv,complexL2_integral_norm_sq]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (add_le_add hu' hv') (by positivity))
  exact le_trans (le_of_eq (by ring)) (pow_le_pow_left₀ (by positivity) hd 2)

end Gauge.Room
end Critical.Shield.Method.Vary
