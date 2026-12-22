import PaperAlignment.PowerGradientList

/-! Riesz representatives of real projections of the physical Gaussian response.
The exterior statement bounds the orthogonal projection in the entire countable sum. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance rieszGradientFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 180000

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
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}




open Spatial.Quartic

open Board Channel

open Local FreeSum Even Metric
local notation "Atom" => UnitTorus × UnitTorus


def noiseRegion (U : Set UnitTorus) (hU : MeasurableSet U) : Submodule ℝ FullNoise where
  carrier := {u | ∀ i, Local.projection U hU (u i) = u i}
  add_mem' {u v} hu hv i := by
    change Local.projection U _ (u i + v i) = u i + v i
    rw [map_add,hu i,hv i]
  smul_mem' c u hu i := by
    change Local.projection U _ (c • u i) = c • u i
    rw [map_smul,hu i]
  zero_mem' i := map_zero _

theorem noiseRegion_mem {U : Set UnitTorus} {hU : MeasurableSet U} {u : FullNoise} :
    u ∈ noiseRegion U hU ↔ ∀ i, Supported (u i) U :=
  forall_congr' fun i => (supported_iff hU (u i)).symm

theorem noiseRegion_closed (U : Set UnitTorus) (hU : MeasurableSet U) :
    IsClosed (noiseRegion U hU : Set FullNoise) := by
  have he : (noiseRegion U hU : Set FullNoise) =
      ⋂ i : ℕ, {u | Local.projection U hU (noiseSlot i u) = noiseSlot i u} := by
    ext u
    simp only [mem_iInter,mem_setOf_eq]
    rfl
  rw [he]
  exact isClosed_iInter fun i => isClosed_eq
    ((Local.projection U hU).continuous.comp (noiseSlot i).continuous) (noiseSlot i).continuous

instance region_complete (U : Set UnitTorus) (hU : MeasurableSet U) :
    CompleteSpace (noiseRegion U hU) := (noiseRegion_closed U hU).completeSpace_coe

variable (k : ℕ) (z : ℕ → Ω) (a : Contact (ℕ → Ω) β)
  (p : Atom) (e : ℂ →L[ℝ] ℝ)

def responseCLM : FullNoise →L[ℝ] ℂ :=
  ((a.S^3/a.base^2:ℝ):ℂ) •
    ((((innerSL ℂ (a.G z (Reading.pulse a p.1))).comp
      (ContinuousLinearMap.apply ℂ UnitTorusL2 (a.G z (Reading.pulse a p.2)))).restrictScalars ℝ).comp
      (h.jointRate noiseSlot k z))

def responseVector : FullNoise :=
  (InnerProductSpace.toDual ℝ FullNoise).symm (e.comp (h.responseCLM k z a p))

theorem response_pair (u : FullNoise) :
    ⟪h.responseVector k z a p e,u⟫_ℝ = e (Reading.jump a z (h.jointRate noiseSlot k z u) p) := by
  rw [responseVector,InnerProductSpace.toDual_symm_apply]
  rfl

private theorem bounded_pair {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v : H} {C : ℝ} (hc : 0 ≤ C) (h : ‖⟪v,v⟫_ℝ‖ ≤ C*‖v‖) : ‖v‖ ≤ C := by
  rw [real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _),sq] at h
  rcases (norm_nonneg v).eq_or_lt with he|he
  · exact he.ge.trans hc
  exact le_of_mul_le_mul_right h he

variable {h k z a p e} {κ r G : ℝ}

theorem HilbertJump.response (hs : h.HilbertJump k z a κ r G) (hg : 0 ≤ G)
    (p : Atom) (e : ℂ →L[ℝ] ℝ) (he : ‖e‖ ≤ 1) :
    ‖h.responseVector k z a p e‖ ≤ G * Real.exp (-(2*κ)*(dist p.1 p.2/r)) ∧
    ∀ M : ℝ, ‖(noiseRegion (ball p.1 (M*r))ᶜ measurableSet_ball.compl).orthogonalProjection
        (h.responseVector k z a p e)‖ ≤
      G*(packing (κ/2)*(Real.exp (κ/2)*Real.exp (-(κ/2)*M))) := by
  have hu (u : FullNoise) : ‖⟪h.responseVector k z a p e,u⟫_ℝ‖ ≤
      ‖Reading.jump a z (h.jointRate noiseSlot k z u) p‖ := by
    rw [response_pair]
    exact (e.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) he)
  constructor
  · apply bounded_pair (by positivity)
    exact (hu _).trans ((hs p _).1.trans_eq (by ring))
  intro M
  let V := noiseRegion (ball p.1 (M*r))ᶜ measurableSet_ball.compl
  let v := V.orthogonalProjection (h.responseVector k z a p e)
  have := packing_nonneg (κ/2)
  apply bounded_pair (by positivity)
  rw [V.inner_orthogonalProjection_eq_of_mem_right v]
  refine (hu _).trans (((hs p v).2 M (noiseRegion_mem.mp v.property)).trans_eq ?_)
  change G*(packing (κ/2)*(Real.exp (κ/2)*Real.exp (-(κ/2)*M)*‖v‖)) = _
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
