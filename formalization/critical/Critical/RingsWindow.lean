import Critical.RingsSmooth
import Critical.JointGood

/-! Any fixed mass exponent buys the desired leakage once the
polynomial observation window has been chosen wide enough. -/
noncomputable section
namespace Critical.Shield.Rings
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance ringsWindowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
local notation "ν₀" => (volume : Measure UnitTorus)
variable {r s t w k D C B n M : ℝ} {a : RealAxis.HeatSymbol} {z : UnitTorus}
    {G : KineticMatrix} {A : Hamiltonian} {V : UnitTorusOperator}

open Method
variable {L S α P : ℝ} {J p : ℕ}

theorem enough (J : ℕ) (hα : 0 < α) : ∃ p : ℕ, (Ladder.power (2*J):ℝ)+2 ≤ p*α := by
  obtain ⟨p,hp⟩ := exists_nat_gt (((Ladder.power (2*J):ℝ)+2)/α)
  exact ⟨p,((div_lt_iff₀ hα).mp hp).le⟩

theorem radius (J p : ℕ) (hL : 2 ≤ L) :
    2 ≤ L^packingPower J p ∧ (L^packingPower J p+1)+2 ≤ L^(packingPower J p+1) := by
  have hh : 1 ≤ L := by linarith only [hL]
  have hx : 3 ≤ L^packingPower J p :=
    le_trans (by norm_num : (3:ℝ) ≤ 2^2)
      ((pow_le_pow_left₀ (by norm_num) hL 2).trans
        (pow_le_pow_right₀ hh (by unfold packingPower; omega)))
  rw [pow_succ]
  constructor
  · linarith only [hx]
  linarith only [hx,mul_le_mul_of_nonneg_left hL (pow_nonneg (zero_le_one.trans hh) (packingPower J p))]

theorem budget (hL : 2 ≤ L) (hP : 0 ≤ P) (hh : 8*P ≤ L) (hn' : n ≤ L)
    (hs : 0 < S) (hs' : S ≤ L) (hw : 0 < w) (hα : 0 < α)
    (hp : (Ladder.power (2*J):ℝ)+2 ≤ p*α) :
    P*n*(2*w/(L^packingPower J p*w))^α ≤ Ladder.leakage S (2*J)/4 := by
  have h₁ : 1 ≤ L := by linarith only [hL]
  have h₀ := zero_lt_one.trans_le h₁
  have h₂ : 2*w/(L^packingPower J p*w) ≤ (L^p)⁻¹ := by
    rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have hi : L^(p+1) ≤ L^packingPower J p :=
      pow_le_pow_right₀ h₁ (by unfold packingPower; omega)
    rw [pow_succ] at hi
    linarith only [mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hL (pow_nonneg h₀.le p)).trans hi) hw.le]
  have h₃ := Real.rpow_le_rpow (by positivity) h₂ hα.le
  let k := Ladder.power (2*J)
  have he : (2*w/(L^packingPower J p*w))^α ≤ (L^(k+2))⁻¹ := by
    rw [Real.inv_rpow (by positivity),← Real.rpow_natCast_mul h₀.le] at h₃
    refine h₃.trans (inv_anti₀ (by positivity) ?_)
    rw [← Real.rpow_natCast,Nat.cast_add,Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le h₁ hp
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hn' hP) he (by positivity) (by positivity)).trans ?_
  change _ ≤ (2*S^k)⁻¹/4
  rw [← div_eq_mul_inv,← one_div,div_div,div_le_div_iff₀ (by positivity) (by positivity),pow_add]
  have hi := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hs' k)
    (show 0 ≤ 8*P*L by positivity)
  have hj := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh h₀.le) (pow_nonneg h₀.le k)
  linarith only [hi,hj]

end Critical.Shield.Rings
