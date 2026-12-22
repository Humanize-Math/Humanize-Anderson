import Critical.TangentFourthProfile

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Block
open PAM4D FixedMass MeasureTheory Modes Filter Topology Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBlockJumpTailFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "ν" => (volume : Measure UnitTorus)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open TwoLoop.Return.Difference.Fourth (cost cost_nonneg cost_neg tariff tariff_nonneg)
open Shield.Alarm Shield.Alarm.Mass
variable {w κ δ A B R C : ℝ} {M N : Op} {x y : UnitTorus} {u v : H}

open Start (Major)

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {E : Set Ω} {n p : ℕ} {X Y : Ω → Op}
local notation "μ" => (P : Measure Ω)
local notation "e" => torusOperatorMode 1

open Shield (testing)
open Decay
open Shield.Method.Vary.Gauge.Shot (liftOp)

theorem transfer_tail (hw : 0 < w) (hu : w ≤ 1) (hk : 0 < κ)
    (ha : 0 ≤ A)
    (ht : ∀ (x : UnitTorus) (R : ℝ) (u : H),
      ‖Decay.weight (shell x w κ R) (M u)‖ ≤ A*‖Decay.weight (shell x w κ R) u‖) :
    Tail (2*w) (4*κ/3) (A*dualCost κ) M := by
  refine ⟨by unfold dualCost; positivity,?_⟩
  intro y x f v hy hx
  let R := dist x y - 3*w
  let ψ := Decay.shell y w κ R
  let H₀ := 1+κ*(1+6*Real.pi)-(2*κ/3)*(R/w)
  have he : ∀ z ∈ testing (2*w) x, 0 ≤ ψ z := by
    intro z hz
    refine (shell_zero y hw hu hk.le _ z ?_).symm.le
    change dist z x ≤ 2*w at hz
    unfold R
    linarith only [hw,hz,dist_triangle x z y,dist_comm x z]
  have hc : ∀ z ∈ testing (3*w) y, ψ z ≤ H₀ := by
    intro z hz
    have hl := (screeningDistanceWeight_bounds y z hw hu hk.le).2
    have hh : screeningDistanceWeight y w κ z ≤ κ*(1+6*Real.pi) := by
      have hh : dist z y ≤ 3*w := hz
      refine (hl.trans (mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*Real.pi)) w)
        (by positivity : 0 ≤ κ/w))).trans_eq ?_
      field_simp
      ring
    exact (cap_bound (screeningDistanceWeight y w κ z - (2*κ/3)*(R/w))).trans
      (by unfold H₀; linarith only [hh])
  have hy' : Inside f y (3*w) := hy.mono (by linarith only [hw])
  have h₀ : ‖Decay.weight ψ (M f)‖ ≤ A*(Real.exp H₀*‖f‖) :=
    (ht y R f).trans (mul_le_mul_of_nonneg_left (norm_exponentialWeight_source_le ψ hc f hy') ha)
  have hh := norm_restricted_le_of_exponentialWeight ψ measurableSet_closedBall he (M f)
  rw [neg_zero,Real.exp_zero,one_mul] at hh
  rw [← inner_conj_symm,Complex.norm_conj]
  refine (inside_inner hx).trans ((mul_le_mul_of_nonneg_left
    (hh.trans h₀) (norm_nonneg _)).trans_eq ?_)
  rw [dist_comm y x,show H₀ = 1+κ*(1+6*Real.pi)+(2*κ/3)*3 +
    -(4*κ/3)*(dist x y/(2*w)) by unfold H₀ R;field_simp;ring,Real.exp_add]
  unfold dualCost
  ring

theorem green_profile (hd : 0 < δ) (hb : 0 ≤ B) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : ℝ}, 0 < w → 2*Real.pi*w ≤ 1 →
    ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      (y : Contact Ω δ), y.a = matrixHeat G hG → y.S=w^2 →
      ∀ z, Prepared (y.b.V z) w B → Flat w n (C*w^2) (y.G z) := by
  obtain ⟨κ,hk,hh⟩ := matrix_transfer hd hb
  obtain ⟨L,hL,hl⟩ := flat_bound (show 0 < 4*κ/3 by positivity) n
  refine ⟨L*(2/δ*dualCost κ),by unfold dualCost; positivity,?_⟩
  intro w hw hπ G hG y hy ht z hz
  have hu : 2*w ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith only [Real.two_le_pi] : (2:ℝ) ≤ 2*Real.pi)
      hw.le).trans hπ
  have hw' : w ≤ 1 := by linarith only [hu,hw]
  have hr := transfer_tail hw hw' hk (by positivity : 0 ≤ 2/δ*w^2)
    (hh hw hw' hπ hG (y.medium hG z hy ht) hz)
  exact (hl hw hu hr).increase hw.le (le_of_eq (by ring))


end Critical.Trajectory.FirstContact.Outer.Block

