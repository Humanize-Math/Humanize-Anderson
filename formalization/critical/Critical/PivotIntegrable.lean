import Critical.PivotFinite

/-! The two resolvents make the differential insertion an integrable
bounded operator. The two legs are estimated at the same sample. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotIntegrableInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}


namespace Gauge.Shot
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (t : Contact Z δ)

theorem insertion_norm (z : Z) (v : State) :
    ‖insertion t z v‖ ≤ 4*‖kinetic v‖ * (2*(1+(‖t.b.V z‖+‖t.a.L t.s‖)*‖t.G z‖)) := by
  unfold insertion
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

theorem finite_sandwich {μ : Measure Z} [IsFiniteMeasure μ] {D : Z → UnitTorusOperator}
    (hV : StronglyMeasurable t.b.V) (hm : ∀ z, ‖t.b.V z‖ ≤ M)
    (hi : Integrable D μ) (v : State) :
    Integrable (fun z => sandwich t z v (D z)) μ := by
  let G := t.S/δ
  let K := 4*‖kinetic v‖ * (2*(1+(M+‖t.a.L t.s‖)*G))
  let c : ℂ := ((-(t.base^2)⁻¹ : ℝ):ℂ)
  have hg (z) : ‖t.G z‖ ≤ G := (t.solve z).choose_spec.2
  have hh (z) : ‖insertion t z v‖ ≤ K := by
    have hu := (norm_nonneg _).trans (hm z)
    refine (insertion_norm t z v).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul (add_le_add (hm z) le_rfl) (hg z)
        (norm_nonneg _) (by positivity))) (by norm_num)) (by positivity)
  have hG := (green_meas t hV).aestronglyMeasurable (μ := μ)
  refine (((integrable_const K).add (hi.norm.mul_const G)).const_mul (‖c‖*G)).mono'
    ((hG.mul ((insertion_meas t hV v).aestronglyMeasurable.add
      (hi.aestronglyMeasurable.mul hG))).const_smul c) (.of_forall fun z => ?_)
  refine (norm_smul_le c (t.G z * (insertion t z v + D z * t.G z))).trans ?_
  change ‖c‖ * _ ≤ ‖c‖*G*(K + ‖D z‖*G)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul (hg z) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hg z)))) (norm_nonneg _)
  exact (norm_add_le _ _).trans (add_le_add (hh z) ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (hg z) (norm_nonneg _))))

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
variable (p : s.Shot y) (h : s.Room w)
local notation "k₀" => s.grid.firstFace y
local notation "c₀" => h.contact p.bound p.arc

theorem finite_tangent (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input) :
    IntegrableOn (fun z => p.tangentMap h z v) (h.safe (k₀)) ν₀ := by
  have hb : StronglyMeasurable (c₀).b.V := by
    have hh := s.potential_meas (s.grid.firstFace y) w
    rw [funext (h.potential (s.grid.firstFace y))] at hh
    exact hh
  exact finite_sandwich (c₀) hb (fun z => h.bounded p.bound (restore W z))
    (h.finite_jet hw p.bound v) v.2.1

end Gauge.Shot
end Critical.Shield.Method.Vary
