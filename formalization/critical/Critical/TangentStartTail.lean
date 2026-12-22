import Critical.ResidualFast
import FixedMass.PhysicalHeatVectorWeighted
import Critical.TangentStartField

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartTailFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartTailTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {v a b d t p c γ : ℝ}

open Ward Shield.RollingNoise.Six
open scoped NNReal ENNReal
local notation "ν" => (volume : Measure UnitTorus)


open Shield (testing)
open Decay Set Residual Shield.Alarm
variable {w κ δ R : ℝ} {x : UnitTorus}

theorem weight_mono (ψ η : C(UnitTorus,ℝ)) (F : H) (L : ℝ)
    (h : ∀ y, ψ y ≤ L + η y) :
    ‖Decay.weight ψ F‖ ≤ Real.exp L * ‖Decay.weight η F‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight ψ) F,
    torusMultiplication_coe (unitTorusExponentialWeight η) F] with y hp hq
  rw [Decay.weight,Decay.weight,hp,hq,norm_mul,norm_mul]
  change ‖(Real.exp (ψ y):ℂ)‖ * ‖F y‖ ≤ Real.exp L * (‖(Real.exp (η y):ℂ)‖ * ‖F y‖)
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le,← mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (h y)) (norm_nonneg _)

theorem weighted_input (hk : 0 ≤ κ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 →
      ∀ (y : Contact Ω δ), y.S = w^2 → ∀ x : UnitTorus,
      ‖Decay.weight (screeningDistanceWeight x w κ) (input y x)‖ ≤ B*w⁻¹^2 := by
  obtain ⟨B,hB,hh⟩ := exists_norm_weighted_restricted_physicalHeatVector_le_interval
    (β := 1) (show (0:ℝ) < 1/16 by norm_num) hk
  refine ⟨B,hB,?_⟩
  intro w hw hu y ht x
  have hw'' := pow_le_one₀ hw.le hu (n := 2)
  have he := hh hw (show 0 < y.S/16 from div_pos y.positive (by norm_num)) hu
    (by linarith only [ht,hw'']) (by linarith only [ht])
    (by linarith only [ht,sq_nonneg w]) x univ MeasurableSet.univ
  have hu' (f : H) : restrictedTorusL2 univ MeasurableSet.univ f = f := by
    apply Lp.ext
    have hc : ⇑(restrictedTorusL2 univ MeasurableSet.univ f) =ᵐ[ν] univ.indicator f :=
      MemLp.coeFn_toLp _
    simpa using hc
  rw [hu'] at he
  exact he

theorem shrink (hk : 0 < κ) (hD : 0 ≤ D) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 →
      ∀ (y : Contact Ω δ), y.S = w^2 → ∀ M : Op,
      (∀ (x : UnitTorus) (R : ℝ) (u : H),
        ‖Decay.weight (shell x w κ R) (M u)‖ ≤
          D*w^2*‖Decay.weight (shell x w κ R) u‖) →
      ∀ (x : UnitTorus) (L : ℝ),
      ‖M (input y x) - cut x (L*w) (M (input y x))‖ ≤ B * Real.exp (-(κ/6*L)) := by
  obtain ⟨C,hC,h⟩ := weighted_input (Ω := Ω) (δ := δ) hk.le
  refine ⟨D*Real.exp 1*C,by positivity,?_⟩
  intro w hw hu y ht M hM x L
  let ψ := shell x w κ (L*w/4)
  have he : ∀ z ∈ (testing (L*w/4) x)ᶜ, 0 ≤ ψ z := by
    intro z hz
    exact (shell_zero x hw hu hk.le _ z (lt_of_not_ge hz)).symm.le
  have hl (z) : ψ z ≤ 1+ -(κ/6*L) + screeningDistanceWeight x w κ z := by
    refine (cap_bound (screeningDistanceWeight x w κ z - (2*κ/3)*(L*w/4/w))).trans_eq ?_
    field_simp
    ring
  rw [cut_outside]
  have hh := norm_restricted_le_of_exponentialWeight ψ measurableSet_closedBall.compl he
    (M (input y x))
  rw [neg_zero,Real.exp_zero,one_mul] at hh
  refine (hh.trans (hM x (L*w/4) _)).trans ?_
  refine (mul_le_mul_of_nonneg_left ((weight_mono _ _ _ _ hl).trans
    (mul_le_mul_of_nonneg_left (h hw hu y ht x) (Real.exp_pos _).le)) (by positivity)).trans_eq ?_
  rw [Real.exp_add]
  field_simp
  ring

end Critical.Trajectory.FirstContact.Outer.Start
