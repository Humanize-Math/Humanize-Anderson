import Critical.TransitArcJetSpeed
import Critical.TransitArcMeanRow
import Critical.TransitArcDuoPrice
import Critical.AnnulusHeatRow

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge
open Tangent Tangent.Origin Tangent.Radii Tangent.Match
open Cubic.Feed (duoScale)
open Trajectory.Body
set_option maxHeartbeats 320000

local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State

variable {N A θ σ J r l g : ℝ} {b : ℝ → Trajectory.Body} {L : Coordinates.Kinetic}

theorem macro_mass (hf : Fit N A θ) (hm : cellMassSpeed A N J σ b r) (hJ : 0 ≤ J) :
    cellMassSpeed A A (2*J) σ b r := by
  have hn := zero_lt_one.trans hf.positive
  have ha := hn.trans_le hf.low
  have hx : A^(1/50:ℝ) ≤ 2*N^(1/50:ℝ) := by
    refine (Real.rpow_le_rpow ha.le hf.high (by norm_num : (0:ℝ) ≤ 1/50)).trans ?_
    rw [Real.mul_rpow zero_le_two hn.le]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le one_le_two (by norm_num)) (by positivity)
  refine lt_of_lt_of_le hm ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left hx hJ).trans_eq (by ring)

/-- Coordinates of a physical mass, coupling and kinetic perturbation measured
on the terminal grid at length A. -/
theorem macro_velocity (hf : Fit N A θ) (hf' : Fit A A θ)
    (hm : cellMassSpeed A N J σ b r) (hs : 0 < σ) (hL : ‖L‖ ≤ 1)
    (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hJ : 0 ≤ J) (h₀' : 64*(J+40) ≤ root N)
    (hg : 0 < g) (hg₁ : g ≤ 1) :
    let e := arcDirection b r l (σ • L)
    let r₀ := Tangent.Radii.radius A A θ 0
    let X := readingVelocity r₀ g e
    σ ≤ duoScale N σ ∧ ‖forward r₀ g X‖ ≤ Real.exp (7*A)*σ ∧
      Readings.size (g/(root A)^2) X ≤ duoScale N σ ∧
      (e ≠ 0 → |Shot.factor A r₀ g X| ≤ σ) := by
  intro e r₀ X
  have hn := hf.positive.le
  have ha := zero_lt_one.trans hf'.positive
  have hr : root N ≤ N := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn
      (by norm_num : (1/100:ℝ) ≤ 1)
  have hN : root N ≤ Real.exp A :=
    hr.trans (hf.low.trans (by linarith only [Real.add_one_le_exp A]))
  have hq : 1 ≤ root N := by linarith only [h₀',hJ]
  have h₁ : (2*J+1601)*σ ≤ duoScale N σ := by
    exact mul_le_mul_of_nonneg_right ((by linarith only [h₀',hJ] : 2*J+1601 ≤ root N).trans
      (le_self_pow₀ hq (by decide : (10:ℕ) ≠ 0))) hs.le
  have hv := jet_speed hf hm hs hL hl (by linarith only [h₀',hJ,hN])
    (by linarith only [h₀',hJ,hN])
  have he : forward r₀ g X = ((0:ℝ),e,(0:State)) :=
    reading_forward (hf'.pos (Nat.zero_le _)) hg e
  rw [he]
  refine ⟨le_mul_of_one_le_left hs.le (one_le_pow₀ hq),hv,?_,?_⟩
  · have h₂ : |l| ≤ 800*σ := (origin_slope hl hs).trans
      (div_le_self (by positivity) (Real.one_le_sqrt.mpr hn))
    have h₃ : ‖σ • L‖ ≤ σ := by
      rw [_root_.norm_smul,Real.norm_eq_abs,abs_of_pos hs]
      exact mul_le_of_le_one_right hs.le hL
    have h₄ := origin_mass hf' (macro_mass hf hm hJ) hs
    have h₅ : |2*g*l| ≤ 1600*σ := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < 2*g)]
      exact (mul_le_mul_of_nonneg_right (by linarith only [hg₁] : 2*g ≤ 2)
        (abs_nonneg l)).trans (by linarith only [h₂])
    simp only [e,X,Readings.size,readingVelocity,Tangent.expense,arcDirection,abs_zero,
      zero_mul,zero_add,abs_norm]
    exact ((add_le_add (add_le_add h₄ h₅) h₃).trans
      (by linarith only [h₁] : 2*J*σ+1600*σ+σ ≤ duoScale N σ))
  intro he₀
  have hz : ((0:ℝ),e,(0:State)) ≠ (0:Input) := by simp [he₀]
  rw [abs_of_pos (Shot.factor_pos _ _ _ _),Shot.factor,he,if_neg hz]
  refine max_le (by change |(0:ℝ)| ≤ σ;rw [abs_zero];exact hs.le) ?_
  rw [div_le_iff₀ (Real.exp_pos _),mul_comm]
  exact hv.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith only [ha])) hs.le)

end Critical.Shield.Method.Vary.Gauge
