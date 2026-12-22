import Critical.AnnulusFreeGradientIntegrate
import Critical.AnnulusFreeGradientSeparate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance gradientFreeOscillationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem ScaledEighth.relax {κ' Z' : ℝ} (h : ScaledEighth u x κ r Z)
    (hr : 0 < r) (hk : κ' ≤ κ) (hz : 0 ≤ Z) (hz' : Z ≤ Z') :
    ScaledEighth u x κ' r Z' := by
  obtain ⟨hi,hb⟩ := h
  have he : ∀ᵐ y ∂ν, ‖weightedColumn (2*κ') r x u y‖^8 ≤
      ‖weightedColumn (2*κ) r x u y‖^8 := by
    filter_upwards [torusMultiplication_coe (Spatial.Fourth.radial (2*κ') r x) u,
      torusMultiplication_coe (Spatial.Fourth.radial (2*κ) r x) u] with y hp hq
    unfold weightedColumn
    rw [hp,hq]
    apply pow_le_pow_left₀ (norm_nonneg _)
    simp only [Spatial.Fourth.radial,ContinuousMap.coe_mk,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hk]) (by positivity))) (norm_nonneg _)
  have hf : Integrable (fun y => ‖weightedColumn (2*κ') r x u y‖^8) ν := by
    refine hi.mono' ((Lp.stronglyMeasurable _).norm.pow 8).aestronglyMeasurable ?_
    filter_upwards [he] with y hy
    rwa [Real.norm_of_nonneg (by positivity)]
  exact ⟨hf,(integral_mono_ae hf hi he).trans (hb.trans (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right hz' (by positivity)) 4))⟩

theorem ScaledSixteenth.pair_bound {v : V} (hu : ScaledSixteenth u x (4*κ) r N)
    (hv : ScaledSixteenth v x (4*κ) r N) (hn : 2 ≤ N) (hr : 0 < r) (hk : 0 ≤ κ)
    (hz : 1 ≤ Z) {R b M γ C : ℝ} (hc : C ≤ N) (hγ : 0 < γ) (hM : 101 ≤ γ*M)
    (hb : 0 < b) (hR : M*Real.log N*b ≤ R)
    (hd : ‖u-v‖ ≤ C*Real.exp (-(γ*(R/b)))) :
    ScaledEighth ((((1/N^12)⁻¹:ℝ):ℂ) • (u-v)) x (4*(κ/8)) r Z :=
  (hu.agreement hv hn hr hk (hd.trans (separation_rate hn hc hγ hM hb hR))).relax hr
    le_rfl zero_le_one hz

end Gauge.Room
end Critical.Shield.Method.Vary
