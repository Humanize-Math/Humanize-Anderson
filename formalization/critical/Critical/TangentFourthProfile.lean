import Critical.OriginMassShift
import Critical.TangentFourthContact
import Critical.TangentFourthFlat

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Block
open PAM4D FixedMass MeasureTheory Modes Filter Topology Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBlockProfileFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def dualCost (κ : ℝ) :=
  Real.exp (1+κ*(1+6*Real.pi)+(2*κ/3)*3)

theorem weighted_tail (hw : 0 < w) (hu : w ≤ 1) (hk : 0 < κ)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (ht : ∀ (x : UnitTorus) (R : ℝ) (u : H),
      ‖Decay.weight (shell x w κ R) (M u)‖ ≤ A*‖Decay.weight (shell x w κ R) u‖)
    (hn : ‖N‖ ≤ B) (hf : Travels N w) :
    Tail (2*w) (4*κ/3) ((1+A*B)*dualCost κ) (1+M*N) := by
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
  have hr : Inside (N f) y (3*w) := (hf _ _ _ hy).mono (by linarith only)
  have hy' : Inside f y (3*w) := hy.mono (by linarith only [hw])
  have h₀ : ‖Decay.weight ψ ((1+M*N) f)‖ ≤
      Real.exp H₀*‖f‖ + A*(Real.exp H₀*(B*‖f‖)) := by
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,
      ContinuousLinearMap.mul_apply,map_add]
    refine (norm_add_le _ _).trans (add_le_add (norm_exponentialWeight_source_le ψ hc f hy')
      ((ht y R (N f)).trans (mul_le_mul_of_nonneg_left
        ((norm_exponentialWeight_source_le ψ hc _ hr).trans
          (mul_le_mul_of_nonneg_left (N.le_of_opNorm_le hn f) (Real.exp_pos _).le)) ha)))
  have hh := norm_restricted_le_of_exponentialWeight ψ measurableSet_closedBall he ((1+M*N) f)
  rw [neg_zero,Real.exp_zero,one_mul] at hh
  rw [← inner_conj_symm,Complex.norm_conj]
  refine (inside_inner hx).trans ((mul_le_mul_of_nonneg_left
    (hh.trans h₀) (norm_nonneg _)).trans_eq ?_)
  rw [dist_comm y x,show H₀ = 1+κ*(1+6*Real.pi)+(2*κ/3)*3 +
    -(4*κ/3)*(dist x y/(2*w)) by unfold H₀ R;field_simp;ring,Real.exp_add]
  unfold dualCost
  ring

theorem profile (hd : 0 < δ) (hb : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : ℝ}, 0 < w → 2*Real.pi*w ≤ 1 →
    ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      (y : Contact Ω δ), y.a = matrixHeat G hG → y.S=w^2 →
      ∀ z, Prepared (y.b.V z) w B → Travels (y.bare z) w →
      ∀ D, 1 ≤ D → ‖y.bare z‖ ≤ D/y.S → Flat w 4 (C*D) (1+liftOp y z) := by
  obtain ⟨κ,hk,hh⟩ := matrix_transfer hd hb
  obtain ⟨L,hL,hl⟩ := flat_bound (show 0 < 4*κ/3 by positivity) 4
  refine ⟨L*((1+2/δ)*dualCost κ),by unfold dualCost; positivity,?_⟩
  intro w hw hπ G hG y hy ht z hz ht' D hD hm
  have hu : 2*w ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith only [Real.two_le_pi] : (2:ℝ) ≤ 2*Real.pi)
      hw.le).trans hπ
  have hw' : w ≤ 1 := by linarith only [hu,hw]
  rw [ht] at hm
  have hd' := zero_le_one.trans hD
  have hr := weighted_tail hw hw' hk (by positivity : 0 ≤ 2/δ*w^2)
    (by positivity : 0 ≤ D/w^2) (hh hw hw' hπ hG (y.medium hG z hy ht) hz) hm ht'
  refine (hl hw hu hr).increase hw.le ?_
  rw [show 1+2/δ*w^2*(D/w^2) = 1+2/δ*D by field_simp;ring]
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (add_le_add_right hD (2/δ*D)) (by unfold dualCost; positivity)) hL)
      (le_of_eq (by ring))


end Critical.Trajectory.FirstContact.Outer.Block

