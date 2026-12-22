import Critical.SpatialRestartFourthSchur

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticGrowthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}


variable {R : ℕ → UnitTorus → ℝ} {M d H T : ℝ}

theorem suffix (h : Path R n M d H ε) (hd : 0 ≤ d) (he : 0 ≤ ε)
    (hT : 0 ≤ T) (ht : ∀ l ≤ n, ∀ x, R l x ≤ T)
    (hij : i ≤ j) (hj : j ≤ n) (x : UnitTorus) (hR : 0 ≤ R i x) :
    R j x ≤ Real.exp (d*(j-i:ℕ)+H)*(R i x + (j-i:ℕ)*(ε*T)) := by
  let c (l : ℕ) := h.charge l x - h.charge i x
  have hm (k : ℕ) (hk : k < n) :
      c (k+1) = c k + h.penalty k x := by
    unfold c Path.charge
    rw [Finset.sum_range_succ]
    ring
  have hi : ∀ l, i ≤ l → l ≤ n →
      0 ≤ c l ∧ R l x ≤ Real.exp (d*(l-i:ℕ)+c l)*(R i x + (l-i:ℕ)*(ε*T)) := by
    intro l hl
    induction l,hl using Nat.le_induction with
    | base => intro; simp [c]
    | succ k hk ih =>
      intro hkn
      obtain ⟨hc,ih⟩ := ih (by omega)
      have hp := h.positive k hkn x
      rw [hm k hkn]
      refine ⟨add_nonneg hc hp,?_⟩
      have ha := h.step k hkn T hT (ht k (by omega)) x
      refine ha.trans ?_
      rw [show k+1-i = k-i+1 by omega,Nat.cast_add,Nat.cast_one]
      have hv : ε*T ≤
          Real.exp (d*((↑(k-i:ℕ):ℝ)+1)+(c k+h.penalty k x)) * (ε*T) :=
        le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by positivity))
      refine (add_le_add (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le) hv).trans_eq ?_
      rw [←mul_assoc, ←Real.exp_add,
        show d+h.penalty k x+(d*(↑(k-i:ℕ):ℝ)+c k) =
          d*((↑(k-i:ℕ):ℝ)+1)+(c k+h.penalty k x) by ring]
      ring
  have hc : c j ≤ H := (sub_le_self _ (h.charge_nonneg (hij.trans hj) x)).trans (h.charge_le hj x)
  exact (hi j hij hj).2.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (add_le_add_left hc _)) (by positivity))

theorem stack_mono {P : ℕ → Heat} {F : ℕ → Field} (h : Stack P F)
    (hij : i ≤ j) : mass (F i) ≤ mass (F j) := by
  induction j,hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine ih.trans ?_
    rw [←h.read k]
    exact (P k).contract _

theorem read_mono (hG : matrixCube G (1/8)) (u : UV) (t : ℝ) (hij : i ≤ j) :
    mass (reads hG u t i) ≤ mass (reads hG u t j) := by
  obtain ⟨_,_,h⟩ := stack_exists hG t
  exact stack_mono (h u) hij

theorem sum_fourth (x y : ℝ) : (x+y)^4 ≤ 8*x^4+8*y^4 := by
  have hh : (x+y)^2 ≤ 2*x^2+2*y^2 := by linarith only [sq_nonneg (x-y)]
  have he := pow_le_pow_left₀ (sq_nonneg _) hh 2
  linarith only [he,sq_nonneg (x^2-y^2)]

end Critical.Shield.Spatial.Quartic
