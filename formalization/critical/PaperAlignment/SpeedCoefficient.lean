import Critical.ClockProfileDet
import Critical.ClockFrozenMeter
import PaperAlignment.SpeedPaper

/-! Transport of the leading coefficient to the anchor G_a. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fieldLeadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C α Z η : ℝ} {r : Rules}


open Trajectory (StripPoint fromPaper)
open Trajectory.Rules (PaperField)
open RealAxis (Controlled)

theorem Gauge.leading_close {x y : State} {ε : ℝ} (hd : 0 < leading x)
    (hu : |leading x| ≤ 1) (hx : matrixCube (G x) (1/8))
    (hxy : dist (kinetic x) (kinetic y) ≤ ε) (he : ε ≤ 1/64) :
    |leading y-leading x| ≤ 36*ε := by
  let H := G y-G x
  have hh (i j) : |H i j| ≤ ε := by
    have h := kinetic_change x (y-x) i j
    rw [add_sub_cancel,map_sub,← dist_eq_norm,dist_comm] at h
    exact h.trans hxy
  have h₀ : 0 < Real.sqrt (G x).det :=
    pos_of_mul_pos_right (inv_pos.mp hd) (by positivity)
  have hc := (TwoLoop.Physical.determinant_bound h₀ hx hh he).2
  rw [show G x + H = G y by unfold H; abel] at hc
  let R := Real.sqrt (G y).det / Real.sqrt (G x).det
  have h₁ : |R-1| ≤ 18*ε := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hc
    unfold R
    linarith only [hc]
  have h₂ : 1/2 ≤ R := by linarith only [he,(abs_le.mp h₁).1]
  have hr : 0 < R := by linarith only [h₂]
  have hp : 0 < Real.sqrt (G y).det := by
    simpa only [zero_mul] using (lt_div_iff₀ h₀).mp hr
  have heq : leading y-leading x = -(leading x*(R-1))/R := by
    have hπ := Real.pi_pos
    unfold leading R
    field_simp
    ring
  rw [heq,abs_div,abs_neg,abs_mul,abs_of_pos hr,div_le_iff₀ hr]
  have hε := dist_nonneg.trans hxy
  refine (mul_le_of_le_one_left (abs_nonneg _) hu).trans (h₁.trans ?_)
  linarith only [mul_le_mul_of_nonneg_left h₂ hε]

theorem Site.leading_anchor (hs : Site W φ m B J R N L n w) (hb : β ≤ 1) (hn : 64 ≤ N)
    (ht : N < (n:ℝ)+1) :
    |Gauge.leading w.2.2 - Gauge.leading w.2.1| ≤ 36*N^(-1/200:ℝ) := by
  obtain ⟨_,_,hh⟩ := hs.gauge
  have hl := hn.trans hs.bottom
  have hn' : 1 ≤ N := by linarith
  have hpos := zero_lt_one.trans_le hn'
  have hn₀ : (4:ℝ) ≤ n := by linarith only [ht,hn]
  have hn₁ : 1 ≤ (n:ℝ) := by linarith
  have h₀ : (n:ℝ) ≤ n^4 := by simpa using pow_le_pow_right₀ hn₁ (show 1 ≤ 4 by decide)
  have h₁ : 64 ≤ 2*(n:ℝ)^4 := by linarith only [h₀,ht,hn]
  have h₂ : (1/(n:ℝ)^4)/2 ≤ 1/64 := by
    rw [div_div,mul_comm _ (2:ℝ)]
    exact one_div_le_one_div_of_le (by norm_num) h₁
  obtain ⟨hd,hu⟩ := Gauge.leading_le hh.valid hb (hpos.trans_le hs.bottom)
  have hx : ‖kinetic w.2.1‖ ≤ 1/8 :=
    hh.valid.small.trans (one_div_le_one_div_of_le (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith only [hl])))
  refine (Gauge.leading_close hd hu (cube _ hx) hs.close h₂).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [div_div,neg_div,Real.rpow_neg hpos.le,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    ((Real.rpow_le_self_of_one_le hn' (by norm_num : (1/200:ℝ) ≤ 1)).trans
      (by linarith only [ht,hn₁,h₀]))

end Critical.Shield.Method.Vary
