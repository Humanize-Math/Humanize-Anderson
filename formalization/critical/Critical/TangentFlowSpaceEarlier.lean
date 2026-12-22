import Critical.TangentFlowSpaceReplay

/-! Projection of a common Gaussian transport to an earlier prefix. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {μ : Measure Ω} {Y N : Ω → ℝ} {a : H} {U : Ω → H}
    {X : Ω → E} {I : H →L[ℝ] E} {s : Tangent.Region μ Y N U}

def Spin.project (k : Spin s X I a) (C : E →L[ℝ] F) :
    Spin s (fun z => C (X z)) (C.comp I) a where
  line b := C (k.line b)
  scalar := by
    filter_upwards [k.scalar] with b hb
    filter_upwards [hb] with t ht
    rw [ht,map_add,map_smul,ContinuousLinearMap.comp_apply]
  localPart b := C (k.localPart b)
  fresh x := C (k.fresh x)
  measurable := C.continuous.comp_stronglyMeasurable k.measurable
  square := by
    refine (k.square.const_mul (‖C‖^2)).mono'
      ((C.continuous.comp_stronglyMeasurable k.measurable).norm.pow _).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _),← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (C.le_opNorm _) _
  gaussian ℓ := k.gaussian (ℓ.comp C)
  turn := by
    filter_upwards [k.turn] with t ht
    filter_upwards [ht] with p hp
    constructor
    · rw [hp.1,map_sub,map_add,map_smul,map_smul]
    filter_upwards [hp.2] with u hu
    rw [hu.1,hu.2,map_sub,map_add,map_smul,map_smul,map_add,map_smul,map_smul]
    exact ⟨rfl,rfl⟩

end Critical.Tangent.Cylindrical

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spaceEarlierFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 890000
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

namespace Room

variable (h : s.Room w)
local instance spaceEarlierSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spaceEarlierBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open scoped ScoreNoise



open Tangent.Cylindrical.Local


theorem truncate_record {l : ℕ} (hj : l ≤ j) (z : ℕ → Ω) :
    h.extendTape j l (h.tape j z) = h.tape l z := by
  funext i
  have hp := lt_of_lt_of_le i.isLt (Nat.succ_le_succ hj)
  simp only [extendTape,ContinuousLinearMap.pi_apply,dif_pos hp,ContinuousLinearMap.proj_apply]
  rfl

theorem truncate_joint {l : ℕ} (hj : l ≤ j) :
    (h.extendTape j l).comp (h.combined (coord (j+1)) j) =
       h.combined (coord (j+1)) l := by
  ext1 u
  funext i
  have hp := lt_of_lt_of_le i.isLt (Nat.succ_le_succ hj)
  simp only [extendTape,combined,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.pi_apply,dif_pos hp,ContinuousLinearMap.proj_apply]
  rfl

namespace RawMotion
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {h} (b : h.RawMotion j Γ I)

theorem swirls_all (ha : 1 ≤ A) (l : ℕ) :
    Nonempty (h.Swirls (coord (j+1)) b.perturb (b.offset : Measure Γ) l) := by
  rcases le_total j l with hl|hl
  · exact b.swirls_after ha hl
  obtain ⟨r⟩ := b.swirls ha
  refine ⟨r.charts,r.budget,?_⟩
  filter_upwards [r.turns] with t ht
  intro i hi
  obtain ⟨k⟩ := ht i hi
  have hp := k.project (h.extendTape j l)
  simp only [h.truncate_record hl,h.truncate_joint hl] at hp
  exact ⟨hp⟩

end RawMotion
end Room
end Gauge
end Critical.Shield.Method.Vary
