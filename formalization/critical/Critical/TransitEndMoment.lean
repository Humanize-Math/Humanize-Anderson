import Critical.TransitEndSamples
import Critical.TransitEndBlock
import Critical.PivotIntegrable

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitEndMomentInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


open scoped ENNReal
open Tangent Tangent.Match
open Trajectory (direction)
open Lifts (MatrixData)
variable {a : ℝ} {X : Tangent.Match.Velocity MatrixData} {U : (ℕ → Ω) → UnitTorusOperator}

theorem sandwich_mem {Z : Type} [MeasurableSpace Z] {δ : ℝ} (t : Contact Z δ)
    {μ : Measure Z} [IsFiniteMeasure μ] {D : Z → UnitTorusOperator} {M : ℝ} {e : ℝ≥0∞}
    (hV : StronglyMeasurable t.b.V) (hm : ∀ z, ‖t.b.V z‖ ≤ M)
    (hi : MemLp D e μ) (v : State) :
    MemLp (fun z => sandwich t z v (D z)) e μ := by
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
  refine (((memLp_const K).add (hi.norm.const_mul G)).const_mul (‖c‖*G)).mono'
    ((hG.mul ((insertion_meas t hV v).aestronglyMeasurable.add
      (hi.aestronglyMeasurable.mul hG))).const_smul c) (.of_forall fun z => ?_)
  refine (norm_smul_le c (t.G z * (insertion t z v + D z * t.G z))).trans ?_
  change ‖c‖ * _ ≤ ‖c‖*G*(K + G*‖D z‖)
  rw [mul_assoc, mul_comm G ‖D z‖]
  refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul (hg z) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hg z)))) (norm_nonneg _)
  exact (norm_add_le _ _).trans (add_le_add (hh z) ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (hg z) (norm_nonneg _))))

theorem blockRow_mem (hw : ∀ᶠ u in 𝓝 w, s.Room u) {n : ℕ} (hn : n ≠ 0)
    (hU : MemLp U n ν) :
    MemLp (p.blockRow h a X U) n ν := by
  let v := forward a w.2.1.2.1 X
  have he : p.blockRow h a X U =ᵐ[ν]
      fun z => sandwich (a₀) z v.2.1 (h.jet v s.surface j₀ z - U z) := by
    filter_upwards [p.tangentMap_eq h hw v] with z hz
    change p.tangentMap h z v + p.noiseRow h U z = _
    rw [hz,noiseRow,terminal,sandwich,sandwich,sub_mul,← add_sub_assoc,
      mul_sub,smul_sub,Complex.ofReal_neg,neg_smul,neg_smul]
    abel
  have hb : StronglyMeasurable (a₀).b.V := by
    have hh := s.potential_meas (s.grid.firstFace y) w
    rw [funext (h.potential (s.grid.firstFace y))] at hh
    exact hh
  exact (memLp_congr_ae he).mpr (sandwich_mem (a₀) hb
    (fun z => h.bounded p.bound (restore W z)) ((h.jet_mem hw hn p.bound v).sub hU) v.2.1)

end Gauge.Shot

namespace Gauge.EndBlock
open scoped ENNReal
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {y : ℝ}
    (p : s.Shot y) (h : s.Room w)
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

/-- The measured physical response is automatically in L¹²⁸ if the
chosen noise transport is in L¹²⁸ at each fixed cutoff. -/
def ofMotion (hw : ∀ᶠ u in 𝓝 w, s.Room u) (a : ℝ)
    (U : Tangent.Match.Velocity Lifts.MatrixData → (ℕ → Ω) → UnitTorusOperator)
    (hu : ∀ X, MemLp (U X) 128 ((ν₀).restrict (h.safe (s.grid.firstFace y)))) :
    EndBlock p h a where
  U := U
  meas X := (hu X).1
  moment X := by
    have hf : MemLp (U X) ((128:ℕ):ℝ≥0∞) ((ν₀).restrict (h.safe (s.grid.firstFace y))) := by
      simpa using hu X
    simpa using p.blockRow_mem h (a := a) (X := X) hw (by decide : (128:ℕ) ≠ 0) hf

end Gauge.EndBlock
end Critical.Shield.Method.Vary
