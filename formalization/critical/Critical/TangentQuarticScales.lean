import Critical.TangentQuarticTarget
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance slotQuarticScalesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance slotQuarticScalesProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ σ γ : ℝ}




private theorem exp_half : Real.exp (1/2) ≤ 2 := by
  have hx := Real.add_one_le_exp (-(1/2))
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at hx
  linarith

theorem age (h : Real.exp (-3*M) ≤ quarterTime t i) (ht : Real.exp t ≤ 1) :
    (i:ℝ) ≤ 3*M ∧ Real.exp (-3*M) ≤ stepRadius t i ∧ stepRadius t i ≤ 1 := by
  have hu : Real.exp (i:ℝ) ≤ (4:ℝ)^i := by
    rw [← mul_one (i:ℝ),Real.exp_nat_mul]
    have hh : Real.exp 1 ≤ 4 := by
      rw [show (1:ℝ) = 1/2+1/2 by norm_num,Real.exp_add]
      nlinarith only [exp_half,Real.exp_pos (1/2)]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hh i
  have ht' : Real.exp (2*t) ≤ 1 := by
    rw [two_mul,Real.exp_add]
    exact mul_le_one₀ ht (Real.exp_pos _).le ht
  have hk : Real.exp (-3*M) ≤ stage t i := h.trans (stage_mono t (Nat.le_succ i))
  have hd := (mul_le_mul_of_nonneg_left hu (Real.exp_pos (-3*M)).le).trans
    (((le_div_iff₀ (by positivity : 0 < (4:ℝ)^i)).mp hk).trans ht')
  rw [← Real.exp_add,Real.exp_le_one_iff] at hd
  have hh := ((sq_le_sq₀ (step_pos t i).le (Real.exp_pos _).le).mp (step_top t i)).trans ht
  refine ⟨by linarith only [hd],?_,hh⟩
  nlinarith only [step_sq t i,h,hh,step_pos t i,quarter_pos t i]

theorem dyadic_ratio {k : ℕ} (hk : k ≤ i) :
    (2:ℝ)^k * stepRadius t i = stepRadius t (i-k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,ih (by omega),mul_comm]
    simpa only [show i - (k+1) + 1 = i-k by omega] using step_half t (i-(k+1))

theorem ratio_large (hm : 1 ≤ M) (hi : ⌈100*Real.log M⌉₊ < i) (t : ℝ) :
    stepRadius t i ≤ stepRadius t (i - ⌈100*Real.log M⌉₊) ∧
    M^50*stepRadius t i ≤ stepRadius t (i - ⌈100*Real.log M⌉₊) := by
  have hM : 0 < M := by linarith
  rw [← dyadic_ratio hi.le]
  refine ⟨le_mul_of_one_le_left (step_pos t i).le (one_le_pow₀ (by norm_num)),
    mul_le_mul_of_nonneg_right ?_ (step_pos t i).le⟩
  let k := ⌈100*Real.log M⌉₊
  calc
    M^50 = Real.exp (50*Real.log M) := by
      rw [show 50*Real.log M = Real.log (M^50) by simp only [Real.log_pow,Nat.cast_ofNat]]; exact (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp ((k:ℝ)*(1/2)) := by
      rw [Real.exp_le_exp]; unfold k; linarith only [Nat.le_ceil (100*Real.log M)]
    _ ≤ _ := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le exp_half _

theorem ratio_fourth (hm : 512 ≤ M) (hs : 0 < s) (h : M^50*s ≤ r) :
    M^60*(4*s)^4 ≤ r^4/2 := by
  have hM : 1 ≤ M := by linarith
  rw [mul_pow,←mul_assoc,le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  calc
    _ = M^60*512*s^4 := by ring
    _ ≤ M^60*M*s^4 := by gcongr
    _ ≤ (M^50*s)^4 := by
      rw [← pow_succ,mul_pow,←pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) (by positivity)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h 4


end Critical.Shield.Spatial.Quartic
