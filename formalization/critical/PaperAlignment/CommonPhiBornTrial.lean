import PaperAlignment.CommonPhiBornWave

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance commonPhiBornTrialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 790000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Shield.Alarm ProbabilityTheory Born
variable {δ C : ℝ} (y : Contact Ω δ)
attribute [local instance] Critical.fourier_separable
open Shield.Prescribed

def bornTrial (h : matrixCube Q (1/8)) (τ g : ℝ) (z : Ω) :=
  oneMode + wave φ W i h τ g z

theorem bornTrial_measure (h : matrixCube Q (1/8)) (τ g : ℝ) :
    Measurable (bornTrial φ W i h τ g) :=
  (continuous_const.add continuous_id).measurable.comp (wave_measure φ W i h τ g)

theorem bornTrial_eq (h : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q h) (g : ℝ) (z : Ω) :
    bornTrial φ W i h y.S g z = trial (y.a.shortGreen y.s) (freeNoise φ W i g z) oneMode := by
  have hh : Shield.Alarm.Mass.green (matrixHeat Q h) y.S = y.a.shortGreen y.s := by
    rw [← hy,Shield.Alarm.Mass.green,Contact.S,RealAxis.HeatSymbol.time,
      Real.sqrt_sq (Real.exp_pos _).le,Real.log_exp,neg_neg]
  rw [bornTrial,wave,hh]
  rfl

variable {R : KineticMatrix} {t : ℝ} (hR : matrixCube R (1/8)) (ht : 0 < t) (hn : 0 < N)
local notation "F₀" => Phi.operator hR ht hn

theorem phi_trial {D : UnitTorus → Ω → ℝ} {T : Ω → UnitTorusOperator}
    (g : ℝ) (h : matrixCube Q (1/8)) (hs : 0 < τ)
    (hi : i.ε * φ.radius < 1 / 2) (ha : amplitudeSq i τ g ≤ 1)
    (hd : Density.Small P D a) (hu : Density.Bounds D T) :
    Measurable (fun z => T z (F₀ (bornTrial φ W i h τ g z))) ∧
    Stay.Second μ (fun z => T z (F₀ (bornTrial φ W i h τ g z))) ((2+6*energyPrice φ)*a) := by
  let V := wave φ W i h τ g
  let X := fun z => T z (F₀ (bornTrial φ W i h τ g z))
  have hm : Measurable X := measurable_operator_apply_random T hu.meas
    ((F₀).continuous.measurable.comp (bornTrial_measure φ W i h τ g))
  have he (z) : ‖X z‖^2 ≤ 2*‖T z oneMode‖^2 + 2*‖T z (F₀ (V z))‖^2 := by
    have hc : F₀ oneMode = Phi.coefficient hR ht hn 0 • oneMode := phi_mode hR ht hn 0
    have hh : ‖X z‖ ≤ ‖T z oneMode‖ + ‖T z (F₀ (V z))‖ := by
      change ‖T z (F₀ (oneMode + V z))‖ ≤ _
      rw [map_add,map_add,hc,map_smul]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (Phi.coefficient_le hR ht hn _)
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hh 2,
      sq_nonneg (‖T z oneMode‖ - ‖T z (F₀ (V z))‖)]
  have he' := (hd.constant hu).combine (phi_response φ W i hR ht hn g h hs hi hd hu)
    (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 2) hm (.of_forall he)
  refine ⟨hm,he'.integrable,he'.bound.trans ?_⟩
  have hh := mul_le_of_le_one_right
    (mul_nonneg hd.positive (show 0 ≤ energyPrice φ from sq_nonneg _)) ha
  linarith only [hh]

end Critical.Trajectory.FirstContact.Outer
