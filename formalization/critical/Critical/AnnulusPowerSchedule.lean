import Critical.AnnulusPowerEnergy

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highScheduleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


/-- A fixed summable allowance near the outer face, plus the
uniform error already incurred at small radii. -/
def start16 : ℝ := 1/10^68
def ramp16 (ε : ℝ) (i : ℕ) := ε + start16*(999/1000)^i

theorem start16_pos : 0 < start16 := by unfold start16; positivity

theorem ramp16_le (hε : 0 ≤ ε) (i : ℕ) : ε ≤ ramp16 ε i ∧ 0 < ramp16 ε i ∧
    ramp16 ε i ≤ ε + start16 := by
  have hp := start16_pos
  unfold ramp16
  refine ⟨le_add_of_nonneg_right (by positivity),by positivity,add_le_add le_rfl ?_⟩
  exact mul_le_of_le_one_right hp.le (pow_le_one₀ (by norm_num) (by norm_num))

theorem ramp16_slow (hε : 0 ≤ ε) (i : ℕ) :
    (ramp16 ε i)^8 ≤ 3/2*(ramp16 ε (i+1))^8 := by
  have hl := (ramp16_le hε i).2.1
  have hm : ramp16 ε i ≤ 1000/999*ramp16 ε (i+1) := by
    unfold ramp16
    rw [pow_succ]
    linarith only [hε]
  refine (pow_le_pow_left₀ hl.le hm 8).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem ramp16_small (he : ε ≤ start16) (i : ℕ) :
    10^64*ramp16 ε i ≤ 1/2 := by
  have hi : ramp16 ε i ≤ start16 + start16 :=
    add_le_add he (mul_le_of_le_one_right start16_pos.le (pow_le_one₀ (by norm_num) (by norm_num)))
  exact (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 10^64)).trans
    (by unfold start16; norm_num)

theorem ramp16_sum (ε : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, ramp16 ε i) ≤ n*ε + 1000*start16 := by
  have hh : ∑ i ∈ Finset.range n, (999/1000:ℝ)^i ≤ 1000 := by
    rw [geom_sum_eq (by norm_num : (999/1000:ℝ) ≠ 1)]
    rw [div_le_iff_of_neg (by norm_num : (999/1000:ℝ)-1 < 0)]
    linarith only [show 0 ≤ (999/1000:ℝ)^n by positivity]
  unfold ramp16
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    ←Finset.mul_sum,mul_comm (1000:ℝ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh start16_pos.le)

open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {B : ℝ}

theorem read_balance16 (hG : matrixCube G (1/8)) (v : UV)
    (hε : 0 ≤ ε) (he : ε ≤ start16) (hr : 12*(Real.exp t)^2 ≤ ε)
    (hb : 0 ≤ B) (ht : mass16 (reads hG v t 1) ≤ start16^8 * B)
    (hd : ∀ i < n, mass16 (diff (reads hG v t) i) ≤
      (start16*(999/1000)^i)^8 * B + ε^8 * mass16 (reads hG v t (i+1))) :
    mass16 (reads hG v t n) ≤ 6*B*Real.exp ((2*10^64)*n*ε) := by
  obtain ⟨P,hP,h⟩ := stack_exists hG t
  have hr₀ : start16 ≤ ramp16 ε 0 := by
    rw [ramp16,pow_zero,mul_one]
    exact le_add_of_nonneg_left hε
  have hp := start16_pos
  have hy : Schedule16 P (reads hG v t) n B (ramp16 ε) := by
    refine ⟨h v,hb,ht.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hr₀ 8) hb),
      fun i _ => (ramp16_le hε _).2.1,fun i _ => ramp16_small he i,
      fun i _ => ramp16_slow hε i,?_,?_⟩
    · intro i _
      rw [hP,← Real.exp_nat_mul]
      have hx := Real.add_one_le_exp ((↑(16:ℕ):ℝ)* -(3*quarterTime t i))
      have hs := stage_le t i
      rw [stage_eq] at hs
      norm_num only [Nat.cast_ofNat] at hx ⊢
      linarith only [hx,hs,hr,(ramp16_le hε i).1]
    intro i hi
    refine (hd i hi).trans ?_
    rw [mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left hε) 8) hb)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε (ramp16_le hε i).1 8) (mass16_nn _))
  have hs : 1 + ramp16 ε 0 ^ 8 ≤ 2 := by
    have hh := ramp16_le hε 0
    have h₀ : ramp16 ε 0 ≤ 1 :=
      hh.2.2.trans ((add_le_add he le_rfl).trans (by unfold start16; norm_num))
    linarith only [pow_le_one₀ hh.2.1.le h₀ (n:=8)]
  have hs' : Real.exp ((2*10^64)*∑ i ∈ Finset.range n, ramp16 ε i) ≤
      3 * Real.exp ((2*10^64)*n*ε) := by
    have he₁ : Real.exp (1/2) ≤ 3 := by
      have hx := Real.add_one_le_exp (-(1/2))
      rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at hx
      linarith only [hx]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he₁
      (Real.exp_pos _).le)
    rw [← Real.exp_add,Real.exp_le_exp]
    have hu : 2*10^64*(1000*start16) ≤ 1/2 := by unfold start16; norm_num
    linarith only [hu,ramp16_sum ε n]
  refine hy.bound.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hs hb) hs'
    (Real.exp_pos _).le (by positivity)).trans_eq ?_)
  ring

end Critical.Shield.Spatial.Quartic
