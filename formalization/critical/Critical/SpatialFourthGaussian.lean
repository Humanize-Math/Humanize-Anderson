import Critical.SpatialFourthInitial

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthGaussianFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance spatialFourthGaussianSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialFourthGaussianBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}




variable (π : ℕ → H →L[ℝ] RealTorusL2)


def seedSheet (d : H) : C(UnitTorus,ℝ) :=
  (-w.2.1.2.1) • ((h.channels 0 0).lift (π 0 d)).val

theorem seedSheet_norm (d : H) :
    ‖h.seedSheet π d‖ ≤ |w.2.1.2.1| * ‖(h.channels 0 0).lift‖ * ‖π 0 d‖ := by
  unfold seedSheet
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun y => ?_
  rw [ContinuousMap.smul_apply,norm_smul,norm_neg,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((((h.channels 0 0).lift (π 0 d)).val.norm_coe_le_norm y).trans
    ((h.channels 0 0).lift.le_opNorm _)) (abs_nonneg _)

theorem seedSheet_energy (d : H) :
    Spatial.Gate.energy (h.seedSheet π d) ≤ |w.2.1.2.1| * ‖π 0 d‖ := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have he (y : UnitTorus) : (h.seedSheet π d y)^2 =
      |w.2.1.2.1|^2 * (((h.channels 0 0).lift (π 0 d)).val y)^2 := by
    change (-w.2.1.2.1 * _)^2 = _
    rw [mul_pow,sq_abs,neg_sq]
  simp_rw [he]
  rw [integral_const_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left ((h.channels 0 0).lift_square _) (sq_nonneg _)

theorem seedSheet_version :
    ∀ᵐ z ∂ν₀, h.Dry z → ∀ (d : H), h.frozenNoise π 0 z d = perturbing (h.seedSheet π d) := by
  have hp := (h.frozen_observed π (Nat.zero_le _)).and (h.accurate 0)
  filter_upwards [hp] with z hz
  intro hs d
  obtain ⟨θ,a,ht,ha,ch⟩ := restricted_path (h.shifts_tape 0) (h.measured_tape 0) hp
    (h.tape 0 z) (h.combined π 0 d)
  have l := h.frozen_leg (Nat.zero_le _) hz.1 (fun n => (ha n).1) ht ch
  have hl : h.Leg 0 z θ a (h.frozenNoise π 0 z d) := by
    refine ⟨l.ne,l.small,?_,?_⟩
    · simpa only [h.frozen_zero] using l.price
    · simpa only [h.frozen_zero] using l.slope
  have hd := h.initial_range hl hs (h.raw_initial_chord hz.2 (fun n => (ha n).2) ch)
  rw [hd]
  change torusMultiplication (-(h.rawMap (h.combined π 0 d 0))) = torusMultiplication (extendField (h.seedSheet π d))
  congr 1
  ext1 y
  let t := (((h.channels 0 0).lift (π 0 d)).val y)
  change -(w.2.1.2.1 • (t:ℂ)) = ((-w.2.1.2.1 * t : ℝ):ℂ)
  rw [Complex.ofReal_mul,Complex.ofReal_neg,neg_mul,Complex.real_smul]

variable {C F : ℝ} {hj : j < s.grid.k}

theorem frozen_initial_energy (hp : RateProbes s K) :
    ∀ᵐ z ∂ν₀, h.Dry z → h.Panel hj z M C F → ∀ (d : H),
      Spatial.Gate.energy (h.frozenRate j z 0 (h.frozenNoise π 0 z d)) / s.grid.t (j+1) ≤
        (seedFactor s C + 2*responseGain m*‖(h.channels 0 0).lift‖*F/s.grid.t (j+1)) *
          |w.2.1.2.1| * ‖π 0 d‖ := by
  filter_upwards [h.seedSheet_version π] with z hz
  intro hd p d
  rw [hz hd d]
  have hh := responseGain_nonneg m
  have hf := p.nonneg
  have ht := s.grid.pos (j+1)
  refine (p.initial_block hp (h.seedSheet π d)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (h.seedSheet_energy π d)
    (show 0 ≤ seedFactor s C by unfold seedFactor; positivity)
  have h₂ := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h.seedSheet_norm π d) hf)
      (by positivity : 0 ≤ 2*responseGain m)) ht.le
  exact (add_le_add h₁ h₂).trans_eq (by ring)
end Room
end Gauge
end Critical.Shield.Method.Vary
