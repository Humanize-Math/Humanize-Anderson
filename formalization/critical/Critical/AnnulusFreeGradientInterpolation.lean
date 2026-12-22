import Critical.AnnulusFreeGradientSixteenth

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance physicalColumnsInterpolationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem power_interpolate_ae (hr : 0 < r) (hb : 14*κ ≤ b) (hT : 0 < T)
    (u : V) (x : UnitTorus) :
    ∀ᵐ y ∂ν, ‖weightedColumn (2*κ) r x u y‖^8 ≤
      T^6 * ‖weightedColumn b r x u y‖^2 +
      (1/T^8) * ‖weightedColumn (2*0) r x u y‖^16 := by
  filter_upwards [torusMultiplication_coe (Spatial.Fourth.radial (2*κ) r x) u,
    torusMultiplication_coe (Spatial.Fourth.radial b r x) u,
    torusMultiplication_coe (Spatial.Fourth.radial (2*0) r x) u] with y h₁ h₂ h₃
  let d := dist y x/r
  let c := Real.exp (3*(2*κ)*d)
  let a := Real.exp (3*b*d)
  have hc : 0 < c := Real.exp_pos _
  have ha : 0 < a := Real.exp_pos _
  have hd : 0 ≤ d := div_nonneg dist_nonneg hr.le
  have he : c^7 ≤ a := by
    unfold c a
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hb hd]
  rw [weightedColumn,weightedColumn,weightedColumn,h₁,h₂,h₃,
    norm_mul,norm_mul,norm_mul]
  simp only [Spatial.Fourth.radial,ContinuousMap.coe_mk,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le,mul_zero,zero_mul,Real.exp_zero,norm_one,one_mul]
  change (c*‖u y‖)^8 ≤ T^6*(a*‖u y‖)^2 + (1/T^8)*‖u y‖^16
  rw [mul_pow,mul_pow]
  rcases le_total ‖u y‖ (c*T) with h | h
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    calc
      _ = c^8 * ‖u y‖^6 * ‖u y‖^2 := by ring
      _ ≤ c^8 * (c*T)^6 * ‖u y‖^2 := by gcongr
      _ = T^6*((c^7)^2 * ‖u y‖^2) := by ring
      _ ≤ _ := by gcongr
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  calc
    _ = (c*T)^8 * ‖u y‖^8 := by ring
    _ ≤ ‖u y‖^8 * ‖u y‖^8 := by gcongr
    _ = _ := by ring

theorem ScaledSixteenth.interpolate {L Y : ℝ} (hr : 0 < r)
    (hb : 14*κ ≤ b) (hZ : 0 < Z) (hL : 0 < L)
    (h : ScaledSixteenth u x 0 r (Z*L^2))
    (hw : ‖weightedColumn b r x u‖ ≤ C*L) (hc : Z^6*C^2+1 ≤ Y^4) :
    ScaledEighth u x κ r (Y*L^2) := by
  obtain ⟨hi,ht⟩ := h
  let T := Z*L/r^2
  have hT : 0 < T := by unfold T; positivity
  let v := weightedColumn b r x u
  have h₂ : Integrable (fun y => ‖v y‖^2) ν :=
    (Lp.memLp v).integrable_norm_pow (p:=2) (by decide)
  have he := power_interpolate_ae hr hb hT u x
  have hm : Integrable (fun y => T^6 * ‖v y‖^2 +
      (1/T^8) * ‖weightedColumn (2*0) r x u y‖^16) ν := (h₂.const_mul (T^6)).add (hi.const_mul (1/T^8))
  have hj : Integrable (fun y => ‖weightedColumn (2*κ) r x u y‖^8) ν := by
    refine hm.mono' ((Lp.stronglyMeasurable (weightedColumn (2*κ) r x u)).norm.pow 8).aestronglyMeasurable ?_
    filter_upwards [he] with y hy
    rwa [Real.norm_of_nonneg (by positivity)]
  refine ⟨hj,(integral_mono_ae hj hm he).trans ?_⟩
  rw [integral_add (h₂.const_mul _) (hi.const_mul _),integral_const_mul,integral_const_mul]
  have hv : (∫ y, ‖v y‖^2 ∂ν) ≤ (C*L)^2 := by
    rw [complexL2_integral_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hw 2
  refine (add_le_add (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ T^6))
    (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1/T^8))).trans ?_
  calc
    _ = (Z^6*C^2+1)*(L^2/r^3)^4 := by unfold T; field_simp; ring
    _ ≤ Y^4*(L^2/r^3)^4 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

end Gauge.Room
end Critical.Shield.Method.Vary
