import PaperAlignment.PowerSchedule

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance evenShiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
open Moment Powers
variable (eP : ℕ) {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}

def damping (eP : ℕ) := (order eP:ℝ)*3/4
theorem damping_pos : 0 < damping eP := by
  unfold damping
  have := order_pos eP
  positivity

theorem shifted_balanceEven (hG : matrixCube G (1/8)) (v : UV)
    (hε : 0 ≤ ε) (he : ε ≤ startEven eP) (hr : damping eP*(Real.exp t)^2 ≤ ε)
    (hb : 0 ≤ B) (ht : massP (order eP) (reads hG v t (k+1)) ≤ startEven eP^(eP+2) * B)
    (hd : ∀ i < n, massP (order eP) (diff (reads hG v t) (k+i)) ≤
      (startEven eP*ratioEven eP^i)^(eP+2) * B + ε^(eP+2) * massP (order eP) (reads hG v t (k+i+1))) :
    massP (order eP) (reads hG v t (k+n)) ≤ 6*B*Real.exp ((2*gainCost eP)*n*ε) := by
  have hrp := ratioEven_pos eP
  have hgain := gainCost_pos eP
  obtain ⟨P,hP,h⟩ := stack_exists hG t
  have hr₀ : startEven eP ≤ rampEven eP ε 0 := by
    rw [rampEven,pow_zero,mul_one]
    exact le_add_of_nonneg_left hε
  have hp := startEven_pos eP
  have hy : ScheduleEven eP (fun i => P (k+i)) (fun i => reads hG v t (k+i)) n B (rampEven eP ε) := by
    have h' : Stack (fun i => P (k+i)) (fun i => reads hG v t (k+i)) := by
      refine ⟨?_,?_⟩
      · intro i
        simp only [←Nat.add_assoc]
        exact (h v).read (k+i)
      · intro i m hi
        simpa only [Nat.add_sub_add_left] using (h v).power (k+i) (k+m) (Nat.add_le_add_left hi k)
    refine ⟨h',hb,ht.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hr₀ (eP+2)) hb),
      fun i _ => (rampEven_le eP hε _).2.1,fun i _ => rampEven_small eP he i,
      fun i _ => rampEven_slow eP hε i,?_,?_⟩
    · intro i _
      rw [hP,← Real.exp_nat_mul]
      have hx := Real.add_one_le_exp ((↑((order eP):ℕ):ℝ)* -(3*quarterTime t (k+i)))
      have hs := stage_le t (k+i)
      rw [stage_eq] at hs
      have hs := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) (order eP))
      unfold damping at hr
      linarith only [hx,hs,hr,(rampEven_le eP hε i).1]
    intro i hi
    simp only [diff,←Nat.add_assoc]
    refine (hd i hi).trans ?_
    rw [mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left hε) (eP+2)) hb)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε (rampEven_le eP hε i).1 (eP+2)) (massEven_nn eP _))
  have hs : 1 + rampEven eP ε 0 ^(eP+2) ≤ 2 := by
    have hh := rampEven_le eP hε 0
    have h₀ : rampEven eP ε 0 ≤ 1 :=
      hh.2.2.trans ((add_le_add he le_rfl).trans (by linarith only [(startEven_small eP).1]))
    linarith only [pow_le_one₀ hh.2.1.le h₀ (n:=eP+2)]
  have hs' : Real.exp ((2*gainCost eP)*∑ i ∈ Finset.range n, rampEven eP ε i) ≤
      3 * Real.exp ((2*gainCost eP)*n*ε) := by
    have he₁ : Real.exp (1/2) ≤ 3 := by
      have hx := Real.add_one_le_exp (-(1/2))
      rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at hx
      linarith only [hx]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he₁
      (Real.exp_pos _).le)
    rw [← Real.exp_add,Real.exp_le_exp]
    have hu := (startEven_small eP).2.2
    linarith only [hu,mul_le_mul_of_nonneg_left (rampEven_sum eP ε n) hgain.le]
  refine hy.bound.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hs hb) hs'
    (Real.exp_pos _).le (by positivity)).trans_eq ?_)
  ring

end Critical.Shield.Spatial.Quartic


