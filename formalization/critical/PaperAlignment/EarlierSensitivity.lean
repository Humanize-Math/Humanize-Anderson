import Critical.AnnulusFreeGradientTwinResponse

/-! Simultaneous perturbation of both the observation and its tangent through the actual activation. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierSensitivityInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {G : ℝ}

theorem earlier_spread_rate_pair (h : s.Room w) (hj : j < s.grid.k) (hp : RateProbes s K)
    (hd : ProbeDifferential m (K^2/(δ₀)) L)
    (v v' : Input) (D D' : Op) (hE : 0 ≤ E) (hU : 0 ≤ U) (hY : 0 ≤ Y) (x : UnitTorus)
    (he : ∀ y, dist y x ≤ r₁ → ‖h.frozenVector j z y-h.frozenVector j z' y‖ ≤ E)
    (hu : ∀ y, dist y x ≤ r₁ →
      ‖h.frozenVectorRate j z v D y-h.frozenVectorRate j z' v' D' y‖ ≤ U)
    (hy : ∀ y, dist y x ≤ r₁ → ‖h.frozenVectorRate j z' v' D' y‖ ≤ Y) :
    let hr := Real.sqrt_pos.mpr (s.grid.pos (j+1))
    let g := m.d.spread hr (h.frozenOutputRate j z v D)
    let g' := m.d.spread hr (h.frozenOutputRate j z' v' D')
    ‖g x-g' x‖ ≤ L*(U+E*Y) ∧ ‖g' x‖ ≤ L*Y := by
  intro hr g g'
  have hl := hd.nonneg
  constructor
  · refine m.d.compare_spread hr (by positivity) x
      (h.frozen_integrable hj z v D) (h.frozen_integrable hj z' v' D') ?_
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

theorem earlier_drive_response (ha : PairDifferential ψ 2 G) (v v' : Input) (D D' : Op)
    (hE : 0 ≤ E) (hU : 0 ≤ U) (hY : 0 ≤ Y) (x : UnitTorus)
    (he : ‖h.drive j z x - h.drive j z' x‖ ≤ L*E)
    (hj : j < s.grid.k) (hp : RateProbes s K) (hd : ProbeDifferential m (K^2/(δ₀)) L)
    (hv : ∀ y, dist y x ≤ r₁ → ‖h.frozenVector j z y-h.frozenVector j z' y‖ ≤ E)
    (hu : ∀ y, dist y x ≤ r₁ →
      ‖h.frozenVectorRate j z v D y-h.frozenVectorRate j z' v' D' y‖ ≤ U)
    (hy : ∀ y, dist y x ≤ r₁ → ‖h.frozenVectorRate j z' v' D' y‖ ≤ Y) :
    ‖h.frozenRate j z v D x-h.frozenRate j z' v' D' x‖ ≤ G*L*(1+L)*(U+E*Y) := by
  have hl := hd.nonneg
  have hg := zero_le_one.trans ha.positive
  obtain ⟨h₁,h₂⟩ := h.earlier_spread_rate_pair hj hp hd v v' D D' hE hU hY x hv hu hy
  let hr := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  let g (t : ℕ → Ω) (w : Input) (U₀ : Op) := m.d.spread hr (h.frozenOutputRate j t w U₀) x
  refine (ha.compare (h.drive_bound j z x) (h.drive_bound j z' x) (g z v D) (g z' v' D')).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁
    (mul_le_mul he h₂ (norm_nonneg _) (by positivity))) hg).trans ?_
  linarith only [mul_nonneg (mul_nonneg hg (sq_nonneg L)) hU]

end Room
end Gauge
end Critical.Shield.Method.Vary