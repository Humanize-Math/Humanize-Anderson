import Critical.AnnulusFreeGradientTwinScore
import Critical.AnnulusFreeGradientTwinDensity
import Critical.TransitFrozenIntegral
import Critical.SpatialFourthPanel
import Critical.AnnulusFrozenDerivative
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusTwinNodeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R : ℝ} {f : UnitTorusDomain}


open Spatial.Gate
variable {i : ℕ} {u : UnitTorusL2} {C T D₀ M : ℝ} {z : ℕ → Ω}
local notation "μ" => (volume : Measure UnitTorus)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₀" => Real.sqrt (σ₀)
local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

set_option Elab.async false
variable {hj : j < s.grid.k} {F ρ : ℝ}


variable {h} {z' : ℕ → Ω} {U E : ℝ}


variable {L Y : ℝ}

theorem frozen_bounded_vector (h : s.Room w) (hj : j < s.grid.k) (hp : RateProbes s K)
    (z : ℕ → Ω) (x : UnitTorus) :
    ‖h.frozenVector j z x‖ ≤ K^2/(δ₀) := by
  have hd : 0 < δ₀ := hd₀
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro l
  let f := (m.probes (r₁)).p l x
  have hg := Frozen.Reference.lower h hj z h.frozen_above
  have hh := Local.range (testing (range₀) x) f (s.grid.pos _) hd hg
  rw [Real.norm_eq_abs]
  exact (abs_of_nonneg hh.1).le.trans (hh.2.trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hp j hj x l) 2) hd.le))

theorem FrozenClean.first_value (hz : h.FrozenClean j z) (x : UnitTorus) :
    h.frozenOutput j z x = first m.H (score (h.frozenVector j z x)) := by
  change decision m.H (δ₀) (score (h.frozenVector j z x))
    (h.frozenRay j z (m.width.B*(r₁)) x) = _
  rcases hz x with hr|hs
  · simp only [decision,second_off (hd₀) hr,mul_zero,add_zero]
  · rw [decision_saturated m.pos hs,first_on m.pos hs]

theorem spread_node_pair (hj : j < s.grid.k) (hp : RateProbes s K)
    (hd : ProbeDifferential m (K^2/(δ₀)) L) (hz : h.FrozenClean j z) (hz' : h.FrozenClean j z')
    (hE : 0 ≤ E) (x : UnitTorus)
    (he : ∀ y, dist y x ≤ r₁ → ‖h.frozenVector j z y-h.frozenVector j z' y‖ ≤ E) :
    let hr := Real.sqrt_pos.mpr (s.grid.pos (j+1))
    ‖m.d.spread hr (h.frozenOutput j z) x - m.d.spread hr (h.frozenOutput j z') x‖ ≤ L*E := by
  intro hr
  refine m.d.compare_spread hr (mul_nonneg hd.nonneg hE) x
    (m.d.pair_input hr (h.frozenNode j) (restore W z))
    (m.d.pair_input hr (h.frozenNode j) (restore W z')) ?_
  intro y hy
  rw [hz.first_value,hz'.first_value]
  exact ((hd (r₁)).value _ _ (h.frozen_bounded_vector hj hp z y) (h.frozen_bounded_vector hj hp z' y)).trans
    (mul_le_mul_of_nonneg_left (he y hy) hd.nonneg)

theorem spread_rate_pair (h : s.Room w) (hj : j < s.grid.k) (hp : RateProbes s K)
    (hd : ProbeDifferential m (K^2/(δ₀)) L)
    (D : Op) (hE : 0 ≤ E) (hU : 0 ≤ U) (hY : 0 ≤ Y) (x : UnitTorus)
    (he : ∀ y, dist y x ≤ r₁ → ‖h.frozenVector j z y-h.frozenVector j z' y‖ ≤ E)
    (hu : ∀ y, dist y x ≤ r₁ →
      ‖h.frozenVectorRate j z 0 D y-h.frozenVectorRate j z' 0 D y‖ ≤ U)
    (hy : ∀ y, dist y x ≤ r₁ → ‖h.frozenVectorRate j z' 0 D y‖ ≤ Y) :
    let hr := Real.sqrt_pos.mpr (s.grid.pos (j+1))
    let g := m.d.spread hr (h.frozenOutputRate j z 0 D)
    let g' := m.d.spread hr (h.frozenOutputRate j z' 0 D)
    ‖g x-g' x‖ ≤ L*(U+E*Y) ∧ ‖g' x‖ ≤ L*Y := by
  intro hr g g'
  have hl := hd.nonneg
  constructor
  · refine m.d.compare_spread hr (by positivity) x
      (h.frozen_integrable hj z 0 D) (h.frozen_integrable hj z' 0 D) ?_
    intro y hxy
    rw [frozenOutputRate,frozenOutputRate,← probe_deriv,← probe_deriv]
    refine ((hd (r₁)).compare (h.frozen_bounded_vector hj hp z y)
      (h.frozen_bounded_vector hj hp z' y) _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add (hu y hxy)
      (mul_le_mul (he y hxy) (hy y hxy) (norm_nonneg _) hE)) hl
  · refine m.d.local_spread hr (by positivity) x ?_
    intro y hxy
    rw [frozenOutputRate,← probe_deriv]
    exact ((fderiv ℝ _ _).le_of_opNorm_le
      ((hd (r₁)).bound _ (h.frozen_bounded_vector hj hp z' y)) _).trans
      (mul_le_mul_of_nonneg_left (hy y hxy) hl)

end Room
end Gauge
end Critical.Shield.Method.Vary
