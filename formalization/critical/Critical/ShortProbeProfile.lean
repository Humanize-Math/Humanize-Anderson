import Critical.ShortProbePayment
import Critical.ShortProbeWindow

/-! The two quarter-heat tests share a deterministic bound and
an improved bound off the exceptional event of the ordinary kernel. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

namespace Probe
open Shield.Alarm.Mass
open Shield.Alarm.OffBall

local notation "μ₀" => (volume : Measure UnitTorus)
variable {w : ℝ} (hw : 0 < w) (z : Record.Box)

open OffBall.Source
variable {A b c C : ℝ} {N : ℝ} {V : UnitTorusOperator}

def Input (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box) (U : UnitTorusOperator)
    (C c : ℝ) : Prop :=
  ∀ x : UnitTorus, w^2 * ‖⟪sensor hw z x,U (ψ hw h₁ z)⟫_ℂ‖ ≤ C*edge c w x 0

def Middle (hw : 0 < w) (z : Record.Box) (U : UnitTorusOperator) (N C c : ℝ) : Prop :=
  ∀ x : UnitTorus, ∀ y ∈ middleBall N w,
    w^4 * ‖smoothKernel hw z U (x,y)‖ ≤ C*edge c w x y

theorem pair_input {D H γ : ℝ} (h₁ : w ≤ 1)
    (ha : 0 ≤ A) (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hc : 0 < c) (hg : 3*c ≤ γ) (h : edgeBound c D)
    (hV : Bound hw A c 0 V) (hs : Local w H γ 0 (second w z))
    (hf : ∀ x, Local w H γ x (probe hw z x)) :
    Input hw h₁ z (((w^2:ℝ):ℂ) • V) (A*(H*D)^2) c := by
  intro x
  rw [sensor_heat,solution_eq,ContinuousLinearMap.smul_apply,map_smul,inner_smul_right,
    inner_smul_right,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  refine le_trans ?_ (estimate hw ha hH hD hc hg h hV (hf x) hs)
  exact le_of_eq (by ring)

theorem pair_middle {D H γ : ℝ}
    (ha : 0 ≤ A) (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hc : 0 < c) (hg : 3*c ≤ γ) (h : edgeBound c D)
    (hV : ∀ y ∈ middleBall N w, Bound hw A c y V)
    (hf : ∀ x, Local w H γ x (probe hw z x)) :
    Middle hw z (((w^2:ℝ):ℂ) • V) N (A*(H*D)^2) c := by
  intro x y hy
  rw [smoothKernel,sensor_heat,sensor_heat,ContinuousLinearMap.smul_apply,inner_smul_right,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  refine le_trans ?_ (estimate hw ha hH hD hc hg h (hV y hy) (hf x) (hf y))
  exact le_of_eq (by ring)

theorem response (ha : 0 ≤ A) (hb : 0 < b) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ᶠ N in atTop, ∀ {w} (hw : 0 < w) (h₁ : w ≤ 1),
      2*w ≤ 1 → 4*Real.pi*w ≤ 1 → ∀ (z : Record.Box) (V : UnitTorusOperator),
      KernelCost (smoothing_pos hw) w A b V →
      let U := ((w^2:ℝ):ℂ) • V
      Input hw h₁ z U C c ∧
        (Low hw N V → Input hw h₁ z U (C*cost N) c ∧ Middle hw z U N (C*cost N) c) := by
  obtain ⟨H,γ,hH,hγ,hh⟩ := bounds
  let c := min (γ/3) (b/2001)
  have hc : 0 < c := by unfold c; positivity
  have hg : 3*c ≤ γ := by linarith only [show c ≤ γ/3 from min_le_left _ _]
  have hb' : 2001*c ≤ b := by linarith only [show c ≤ b/2001 from min_le_right _ _]
  obtain ⟨D,hD,hd⟩ := edges hc
  refine ⟨(1+A)*(H*D)^2,c,by positivity,hc,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop c⁻¹] with N hn hl
  intro w hw h₁ hu hm z V hk U
  have he : Real.log N ≤ c*N^4 := by
    have ht := (inv_le_iff_one_le_mul₀ hc).mp hl
    rw [mul_comm N c] at ht
    have hr := mul_le_mul_of_nonneg_right ht (zero_lt_one.trans_le hn).le
    rw [one_mul, mul_assoc,← sq] at hr
    exact (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hn)).trans
      ((sub_le_self _ zero_le_one).trans (hr.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (by decide : 2 ≤ 4)) hc.le)))
  obtain ⟨hs,hf⟩ := hh hw hu hm z
  constructor
  · have hb'' : c ≤ b := by linarith only [hc,hb']
    refine pair_input hw z h₁ (by positivity) hH hD hc hg hd ?_ hs hf
    exact ordinary hw (by positivity) hc hb'' (fun u v =>
      (hk u v).trans (mul_le_mul_of_nonneg_right (by linarith only [ha]) (Real.exp_pos _).le)) 0
  intro hlow
  have hv : ∀ y ∈ middleBall N w, Bound hw ((1+A)*cost N) c y V :=
    fun _ hy => local_gain hw ha hc hb' hn he hk hlow hy
  have hz : (0:UnitTorus) ∈ middleBall N w := Metric.mem_closedBall_self (by positivity)
  have hp : 0 ≤ (1+A)*cost N := by unfold cost; positivity
  rw [mul_right_comm _ ((H*D)^2)]
  exact ⟨pair_input hw z h₁ hp hH hD hc hg hd (hv 0 hz) hs hf,
    pair_middle hw z hp hH hD hc hg hd hv hf⟩

end Probe
end Critical.ShortTest.ShortAt
