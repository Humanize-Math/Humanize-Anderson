import Critical.BornChaos
import Critical.BornTrial

/-! Natural units at radius sqrt(τ). A multiply by the actual
unclipped field costs at most one more power of g τ / ε² in L². -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance bornEnergyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000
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

def energyPrice (φ : UnitTorusMollifier) := ((2 * φ.radius)^2 * φ.bound)^2
def amplitudeSq (i : Cutoff) (τ g : ℝ) := g^2 * τ^2 / i.ε^4

def wave (h : matrixCube Q (1/8)) (τ g : ℝ) (z : Ω) : UnitTorusL2 :=
  Shield.Alarm.Mass.green (matrixHeat Q h) τ (freeNoise φ W i g z oneMode)

def quadraticWave (h : matrixCube Q (1/8)) (τ g : ℝ) (z : Ω) : UnitTorusL2 :=
  (τ:ℂ) • freeNoise φ W i g z (wave φ W i h τ g z)

theorem second_scale {X : Ω → UnitTorusL2} {A : ℝ} (h : Stay.Second μ X A) (c : ℝ) :
    Stay.Second μ (fun z => (c:ℂ) • X z) (c^2*A) := by
  constructor
  · simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    exact h.integrable.const_mul _
  simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.bound (sq_nonneg _)

theorem wave_energy (h : matrixCube Q (1/8)) (ht : 0 < τ)
    (hi : i.ε * φ.radius < 1 / 2) (g : ℝ) :
    Stay.Second μ (wave φ W i h τ g) (energyPrice φ * amplitudeSq i τ g) ∧
    Stay.Second μ (quadraticWave φ W i h τ g)
      (noiseCost φ * energyPrice φ * amplitudeSq i τ g ^ 2) := by
  have he : wave φ W i h τ g = fun z => (g:ℂ) • response φ W i h τ 0 z := by
    funext z
    rw [wave,freeNoise,ContinuousLinearMap.smul_apply,map_smul]
    rfl
  have hu : Stay.Second μ (wave φ W i h τ g) (energyPrice φ * amplitudeSq i τ g) := by
    rw [he]
    convert second_scale (response_zero φ W i h ht (noise_second φ W i hi)) g using 1
    unfold energyPrice amplitudeSq
    ring
  have hc : ClosedChaos W (wave φ W i h τ g) := by
    intro j
    simp only [he,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    exact (response_closed φ W i h ht 0 j).smul _
  have hx := hc.multiply (a := physical φ W i Q h) (φ := φ) rfl hi hu
  refine ⟨hu,?_⟩
  convert second_scale (second_scale hx g) τ using 1
  unfold amplitudeSq
  change _ = τ^2*(g^2*(noiseCost φ*(energyPrice φ*(g^2*τ^2/i.ε^4))/i.ε^4))
  ring

end Critical.Trajectory.FirstContact.Outer
