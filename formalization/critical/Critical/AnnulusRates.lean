import Critical.AnnulusLeg
import Critical.MeterSensorForms

/-! A scale-free factor for the mask variation after one insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small


variable (h : s.Room w)
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.Leg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
namespace Leg


include l hj in
theorem comparison :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      Above (decisionMatrix) (h.layer j (a n)) (decisionMatrix) (h.layer j z) τ (|θ n| * C) ∧
      Above (decisionMatrix) (h.layer j z) (decisionMatrix) (h.layer j (a n)) τ (|θ n| * C) := by
  obtain ⟨K,hK,hu⟩ := l.price
  have ht := s.grid.pos (j+1)
  have hd := q.setup.pos
  refine ⟨17*K*(τ/δ₀),by positivity,?_⟩
  filter_upwards [hu] with n hn
  rw [show |θ n| * (17*K*(τ/δ₀)) = 17*(|θ n| * K)*(τ/δ₀) by ring]
  exact ⟨tape_gate h hj (a n) z hn,tape_gate h hj z (a n) (by rwa [norm_sub_rev])⟩

private theorem larger {a : RealAxis.HeatSymbol} {T T' : Hamiltonian}
    {t δ r r' : ℝ} (ht : 0 < t) (hd : 0 < δ)
    (hg : Screen.Lower a (Screen.form T') t δ) (hr : r ≤ r')
    (hh : Above a T a T' t r) : Above a T a T' t r' := fun u =>
  (hh u).trans (mul_le_mul_of_nonneg_right (by gcongr)
    (le_trans (show 0 ≤ δ/t*‖(u:UnitTorusL2)‖^2 by positivity) (hg u)))

include l hj in
theorem approximate : Local.Approximates (decisionMatrix) (h.layer j z) (fun _ => (decisionMatrix))
    (fun n => h.layer j (a n)) τ := by
  intro ε he
  obtain ⟨C,_,hc⟩ := l.comparison hj
  have ht := l.small.abs.mul_const C
  rw [abs_zero,zero_mul] at ht
  have hd : 0 < δ₀ := mul_pos (by norm_num) q.setup.pos
  filter_upwards [hc,ht.eventually (gt_mem_nhds he)] with n hn he'
  exact ⟨larger (s.grid.pos _) hd (h.decision_gap hj (a n)) he'.le hn.2,
    larger (s.grid.pos _) hd (h.decision_gap hj z) he'.le hn.1⟩

include hj in
theorem approximate_self (h : s.Room w) (z : ℕ → Ω) :
    Local.Approximates (decisionMatrix) (h.layer j z) (fun _ => (decisionMatrix))
      (fun _ => h.layer j z) τ := by
  intro ε he
  have hd : 0 < δ₀ := mul_pos (by norm_num) q.setup.pos
  have hh : Above (decisionMatrix) (h.layer j z) (decisionMatrix) (h.layer j z) τ ε :=
    larger (s.grid.pos _) hd (h.decision_gap hj z) he.le (fun _ => by rw [add_zero,one_mul])
  exact .of_forall fun _ => ⟨hh,hh⟩

private theorem step_rate (h : s.Room w) (j : ℕ) (u z : ℕ → Ω) (r : ℝ)
    (f : UnitTorusDomain) :
    Local.rate (decisionMatrix) (h.layer j u) (decisionMatrix) (h.layer j z) τ r f =
    Local.quad (r⁻¹ • (s.potentialAt j w u - s.potentialAt j w z)) (f:UnitTorusL2) := by
  simp only [Local.quad,Local.rate,Local.energy,Room.layer,Screen.level,
    Screen.form,Sample.apply,h.potential,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,
    inner_add_left,inner_sub_left,Complex.sub_re,Complex.add_re]
  ring

include l hj in
theorem rates :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ u,
      |Local.rate (decisionMatrix) (h.layer j (a n)) (decisionMatrix) (h.layer j z) τ (θ n) u| ≤
        C * Local.energy (decisionMatrix) (h.layer j z) τ u := by
  obtain ⟨K,hK,hv⟩ := l.price
  have ht := s.grid.pos (j+1)
  have hd : 0 < δ₀ := mul_pos (by norm_num) q.setup.pos
  refine ⟨K*(τ/δ₀),by positivity,?_⟩
  filter_upwards [l.ne,hv] with n hn hv'
  intro u
  rw [step_rate,mul_assoc]
  refine (Local.quad_bound _ _).trans (mul_le_mul ?_ ?_ (sq_nonneg _) hK)
  · rw [norm_smul ((θ n)⁻¹) (s.potentialAt j w (a n)-s.potentialAt j w z),Real.norm_eq_abs,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr hn)]
    exact hv'
  exact (le_of_eq (show ‖(u:UnitTorusL2)‖^2 = τ/δ₀*(δ₀/τ*‖(u:UnitTorusL2)‖^2)
      by field_simp;ring)).trans
    (mul_le_mul_of_nonneg_left (h.decision_gap hj z u) (by positivity))

include l hj in
theorem reading_limit (S : Set UnitTorus) (p : UnitTorusL2) :
    Tendsto (fun n => (θ n)⁻¹ • (h.value j (a n) S p - h.value j z S p)) atTop
      (𝓝 (h.slope j z 0 D S p)) := by
  obtain ⟨K,hK,hm⟩ := l.rates hj
  have hq : ∀ u : UnitTorusDomain,
      Tendsto (fun n => Local.rate (decisionMatrix) (h.layer j (a n)) (decisionMatrix) (h.layer j z)
        τ (θ n) u) atTop (𝓝 (Screen.form (kineticJet 0) u + Local.quad D (u:UnitTorusL2))) := by
    intro u
    simp only [step_rate,sensor_zero,zero_add]
    exact (Complex.continuous_re.tendsto _).comp (l.slope u u)
  have hd := Local.derivative_limit S p (s.grid.pos _) (mul_pos (by norm_num) q.setup.pos)
    (h.decision_gap hj z) (.of_forall fun n => h.decision_gap hj (a n)) (.of_forall fun _ => h.decision_gap hj z)
    (l.approximate hj) (approximate_self hj h z) l.ne hK hm hq
  rw [Room.slope,sensor_split]
  exact hd.congr fun n => div_eq_inv_mul _ _

end Leg
end Room
end Gauge
end Critical.Shield.Method.Vary
