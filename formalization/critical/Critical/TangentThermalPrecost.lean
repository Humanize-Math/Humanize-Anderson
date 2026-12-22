import Critical.TangentThermalPrepatch
import Critical.TangentThermalPreleg

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thermalPrecostInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
namespace Room
open Shot Shot.Backheat



variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {i j : ℕ}

theorem patch_price (h : s.Room w) {u : ℝ} (hi : i ≤ s.grid.k) (hu : u ∈ s.grid.arc i)
    (hj : j ≤ s.grid.k) :
    Shot.price s i j ≤ |q.setup.loss.K*q.setup.M| * A/(h.contact hi hu).S := by
  let b := h.contact hi hu
  have hm := q.setup.nonneg
  have hp := b.positive
  rw [le_div_iff₀ hp,mul_comm]
  unfold Shot.price
  rw [Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul _ _ q.setup.M ?_).trans ?_
  · intro l hl
    obtain ⟨hl,hu'⟩ := Finset.mem_Ico.mp hl
    have hw := hu.2.trans (s.grid.logPoint_mono (Nat.succ_le_succ hl))
    have hb : b.S ≤ s.grid.t (l+1) := by
      have hh : RealAxis.HeatSymbol.time (-u) ≤
          RealAxis.HeatSymbol.time (-(s.grid.logPoint (l+1))) := by
        rw [RealAxis.HeatSymbol.time,RealAxis.HeatSymbol.time,neg_neg,neg_neg]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hw) 2
      rw [s.grid.logPoint_time,min_eq_left (show l+1 ≤ s.grid.k by omega)] at hh
      exact hh
    rw [priceAt,← mul_div_assoc,div_le_iff₀ (s.grid.pos _),mul_comm]
    exact mul_le_mul_of_nonneg_left hb hm
  · rw [nsmul_eq_mul,Nat.card_Ico]
    have hn : (↑(j-i):ℝ) ≤ q.setup.loss.K*A :=
      (Nat.cast_le.mpr ((Nat.sub_le _ _).trans hj)).trans s.grid.count
    refine (mul_le_mul_of_nonneg_right hn hm).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) s.pos.le

theorem patch_leak {γ : ℝ} (ha : 2 ≤ A) (hγ : γ ≤ 1/12800) :
    leak ⌊A⌋₊ ≤ 4*Real.exp (-(γ*A^2)) := by
  have hh : A/2 ≤ (⌊A⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one A,ha]
  have hb : (A/2)^2 ≤ (⌊A⌋₊:ℝ)^2 := pow_le_pow_left₀ (by linarith) hh _
  unfold leak
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  linarith only [hb,mul_le_mul_of_nonneg_right hγ (sq_nonneg A)]

theorem patch_scale {p F E C L r η e : ℝ} (hr : 0 < r)
    (hp : 0 ≤ p) (hF : 0 ≤ F) (hE : 0 ≤ E)
    (hη : 0 ≤ η) (he : 0 ≤ e) (heu : e ≤ 1)
    (hp' : p ≤ L*A/r) (hf : F ≤ C/r) (hx : E ≤ F*e) (hy : η ≤ 4*e) :
    p*(F+E) ≤ (2*L*C)*A/r^2 ∧
    p*(E+2*η*(F+E)) ≤ (17*L*C)*A/r^2*e := by
  have h₀ : F+E ≤ 2*(C/r) := by
    linarith only [hf,hx,mul_le_of_le_one_right hF heu]
  constructor
  · exact (mul_le_mul hp' h₀ (by positivity) (hp.trans hp')).trans_eq (by field_simp;ring)
  have h₁ := hx.trans (mul_le_mul_of_nonneg_right hf he)
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 2)) h₀
    (by positivity) (by positivity)
  exact (mul_le_mul hp' (add_le_add h₁ h₂) (by positivity) (hp.trans hp')).trans_eq
    (by field_simp;ring)

end Room
end Gauge
end Critical.Shield.Method.Vary
