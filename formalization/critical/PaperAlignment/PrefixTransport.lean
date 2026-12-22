import PaperAlignment.PrefixPulse
import PaperAlignment.PrefixMotion

/-! Carrying the left-hand estimate across the inserted layers. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set OffBall

open Alarm.OffBall.Source


local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

open Scan Force Collar
variable {σ : ℝ}

theorem transport_thermal (hσ : 0 < σ)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (hm : m.Profiles) (hv : MovingProbes m) :
    ∃ C D : ℝ, 1 ≤ C ∧ 0 ≤ D ∧ ∀ᶠ n in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = n →
      AdmissibleRecord W φ q m L B J a →
      ∀ {i j : ℕ}, i ≤ j → j ≤ a.r.k → priorSafe a P j →
      ∀ {y}, y ∈ a.r.arc i → ∀ {x}, x ∈ a.r.arc j → y ≤ x →
      ∀ {t : ℝ} (ht : 0 < t), σ*(Real.exp x)^2 ≤ t → t ≤ radiusTime y/16 →
      ∀ {A E : ℝ}, 0 ≤ A → 0 < E → D ≤ E →
      Arc.Band (supply P) ht (Real.exp y) (courseField a i y) n A E →
      let S := C*(8*C)^(j-i)
      Arc.Band (supply P) ht (Real.exp x) (courseField a j x) n (S*A) (S*E) := by
  obtain ⟨C,hC,hc⟩ := motion_thermal hσ W φ m L B J hv
  obtain ⟨D,hD,hd⟩ := pulse_thermal W φ m (L+1) B hm hσ
  have hc' := zero_lt_one.trans_le hC
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [hc,hd] with n hc hd a ha ho i j ij hj hp y hy x hx hxy t ht ht₁ ht₂ A E hA hE he hV
  subst n
  induction j, ij using Nat.le_induction generalizing x with
  | base =>
    simp only [Nat.sub_self,pow_zero,mul_one]
    exact hc rfl ho hj hp hy hx hxy ht ht₁ ht₂ hA hE hV
  | succ j hij ih =>
    let z := a.r.logPoint (j+1)
    have hzy : y ≤ z := hy.2.trans (a.r.logPoint_mono (Nat.succ_le_succ hij))
    have hzx : z ≤ x := hx.1
    have hu : t ≤ radiusTime z/16 :=
      ht₂.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_le_exp.mpr hzy) 2) (by norm_num))
    have hl : σ*(Real.exp z)^2 ≤ t := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Real.exp_pos _).le (Real.exp_le_exp.mpr hzx) 2) hσ.le).trans ht₁
    have hp' : priorSafe a P j := fun l h => hp l (Nat.lt_succ_of_lt h)
    let S := C*(8*C)^(j-i)
    have hS : 1 ≤ S := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by linarith))
    have hS' := zero_lt_one.trans_le hS
    have h0 := ih (Nat.le_of_succ_le hj) hp' (a.r.arc_right j) hzy hl
    have hT := hd ho.origin rfl j hj hp ht hl (by
      change t ≤ (Real.exp z)^2/4
      unfold radiusTime at hu
      linarith only [hu,ht])
    have hm' := (ho.control_stationary hv hj (a.r.arc_left (j+1))).1.meas
    have h1 := h0.pulse (Real.exp_pos _) a.i.length_pos (mul_nonneg hS'.le hA)
      (mul_pos hS' hE) hD (he.trans (le_mul_of_one_le_left hE.le hS)) hm'
      (fun z' => by unfold pulseField; abel) hT
    have h2 := hc rfl ho hj hp (a.r.arc_left (j+1)) hx hzx ht ht₁ hu
      (show 0 ≤ 8*(S*A) by positivity) (show 0 < 8*(S*E) by positivity) h1
    have hh (X : ℝ) : C*(8*C)^(j+1-i)*X = C*(8*(S*X)) := by
      rw [show j+1-i = j-i+1 by omega,pow_succ]
      unfold S
      ring
    dsimp only
    rw [hh A,hh E]
    exact h2

end PointCut
end Critical.Shield.Method
