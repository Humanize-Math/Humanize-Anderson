import Critical.SpatialWindowCallback

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialWindowShiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
set_option synthInstance.maxHeartbeats 120000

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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)



local instance spatialWindowShiftSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialWindowShiftBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

variable {D : ℕ}
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
local notation "range₀" => m.dependency*(⌊A⌋₊:ℝ)*Real.sqrt (t₀)



def movingRate (hk : k ≤ endIndex) (X : TangentV) (hi : i ≤ k) (l : ℕ)
    (z : ℕ → Ω) (x : UnitTorus) :=
  scaling w A (r₀) X * ‖(h₀).frozenVectorRate l z 0
    (d.frozenMotion hk X l z - d.frozenMotion (hi.trans hk) X l z) x‖

theorem movingRate_exact (hk : k ≤ endIndex) (X : TangentV) (hi : i ≤ k)
    (hl : l < s.grid.k) (hp : RateProbes s K) :
    ∀ᵐ z ∂ν₀, ∀ x, d.movingRate hk X hi l z x = scaling w A (r₀) X *
      ‖∫ t, ∑ p ∈ d.batch hk i,
        d.sensorLine hl hp z x ((d.motion hk X).perturb.term t p z)‖ := by
  filter_upwards [d.prefix_average hi hk X, d.term_integrable hk X] with z hz ht
  intro x
  let T := d.sensorLine hl hp z x
  let F := (d.motion hk X).perturb
  have hu : Integrable (fun t => ∑ p ∈ d.batch hk i, F.term t p z) volume :=
    integrable_finset_sum _ (fun p h => ht p (Finset.mem_filter.mp h).1)
  have he : T ((d.motion hk X).perturb.average volume z -
      (d.motion (hi.trans hk) X).perturb.average volume z) =
      ∫ t, ∑ p ∈ d.batch hk i, T (F.term t p z) := by
    rw [hz, ← T.integral_comp_comm hu]
    simp only [map_sum]
  have hs : (h₀).frozenVectorRate l z 0 (d.frozenMotion hk X l z -
      d.frozenMotion (hi.trans hk) X l z) x =
      T ((d.motion hk X).perturb.average volume z -
        (d.motion (hi.trans hk) X).perturb.average volume z) := by
    unfold T sensorLine
    rw [ContinuousLinearMap.comp_apply, map_sub]
    rfl
  exact congrArg (fun y => (scaling w A (r₀) X)*‖y‖) (hs.trans he)

theorem movingRate_meas (hk : k ≤ endIndex) (hu : i ≤ k)
    (hl : l < level s N θ k) (hp : RateProbes s K) :
    ∃ F : (ℕ → Ω) → UnitTorus → ℝ, Measurable (Function.uncurry F) ∧
      (∀ z x, 0 ≤ F z x) ∧ (∀ z, ∃ b : ℝ, ∀ x, F z x ≤ b) ∧
      ∀ᵐ z ∂μ₀, F z = d.movingRate hk X hu l z := by
  let hi := hu.trans hk
  let U z := d.frozenMotion hk X l z - d.frozenMotion hi X l z
  have hj := hl.trans_le (s.scheduled d.fit d.small hk).bound
  have hm : AEStronglyMeasurable U (μ₀) :=
    (((d.motion hk X).frozen_strong hj.le).sub
      ((d.motion hi X).frozen_strong hj.le)).mono_measure
      (Measure.restrict_mono ((h₀).frozen_later hl.le) le_rfl)
  let V := hm.mk U
  have hs : 0 ≤ (σ₀) := (Shot.factor_pos A (r₀) w.2.1.2.1 X).le
  refine ⟨fun z x => (σ₀)*‖(h₀).frozenVectorRate l z 0 (V z) x‖,
    measurable_const.mul ((h₀).frozen_vector_joint hj 0 hm.stronglyMeasurable_mk).norm,
    fun z x => mul_nonneg hs (norm_nonneg _), ?_, ?_⟩
  · intro z
    refine ⟨(σ₀)*(sensorCost q K * (t₀) * ‖V z‖),fun x => mul_le_mul_of_nonneg_left ?_ hs⟩
    exact (h₀).frozen_kinetic_sensor hj z hp
      (by simp [Trajectory.Body.kinetic]) le_rfl x
  · filter_upwards [hm.ae_eq_mk] with z hz
    change U z = V z at hz
    rw [← hz]
    rfl


variable {χ : ℝ}

theorem movement_ticket (hk : k ≤ endIndex) (X : TangentV)
    (hi : i ≤ k) (hl : l < s.grid.k) (hp : RateProbes s K) (hL : l < level s N θ k)
    (hg : d.GuardRadii hk i l D)
    (hh : d.UniformGradient k hp χ E) (x : UnitTorus) :
    ∀ᵐ z ∂μ₀, z ∉ E → ‖d.movingRate hk X hi l z x‖ ≤
      ((scaling w A (r₀) X)*strip χ A) * ‖d.hitSum hk X i D x z‖ := by
  let S := d.batch hk i
  have ht := (ae_ball_iff S.countable_toSet).mpr
    (fun p hat => d.missed_rate hk X hl hp hL hg x hat)
  filter_upwards [hh,ht,ae_restrict_of_ae (d.movingRate_exact hk X hi hl hp),
    ae_restrict_of_ae (d.hits_integrable hk X D x)] with z hz hu hr hi
  intro he
  have hs : 0 < scaling w A (r₀) X := Shot.factor_pos _ _ _ _
  rw [hr x,norm_mul,Real.norm_of_nonneg hs.le,norm_norm,mul_assoc (scaling w A (r₀) X)]
  refine mul_le_mul_of_nonneg_left ?_ hs.le
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.le_norm_self _) (strip_nn χ A))
  rw [hitSum,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hi i).const_mul _) ?_
  filter_upwards [(ae_ball_iff S.countable_toSet).mpr hu] with t hs
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p h₁ => ?_)
  by_cases hb : dist x (place p.1 t) < A^D/lattice N A θ k p.1.1.1
  · rw [hits,if_pos hb,one_mul]
    exact ((d.sensorLine hl hp z x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hz he l hL hl x) (norm_nonneg _))
  · have hm : hits D x t p = 0 := if_neg hb
    rw [hs p h₁ hm,hm,norm_zero,zero_mul,mul_zero]

end Board
end Gauge
end Critical.Shield.Method.Vary
