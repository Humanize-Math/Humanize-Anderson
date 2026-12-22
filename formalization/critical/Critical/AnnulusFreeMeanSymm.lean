import Critical.AnnulusFreeJointSymm
import Critical.AnnulusFreeSiteReal
import Critical.AnnulusFreeMeanShift
import Critical.AnnulusFreeEntryLaw

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularCplSelfFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 830000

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

namespace Shot

open Tangent.Match
open Lifts (MatrixData)
open scoped ComplexConjugate

variable (p : s.Shot y) (h : s.Room w)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "k₀" => s.grid.firstFace y

theorem expected_symmetric (hw : ∀ᶠ u in 𝓝 w, s.Room u) (σ : ℝ) (X : Bloc)
    (f g : UnitTorusL2) :
    ⟪p.expected h σ X f,g⟫_ℂ = ⟪f,p.expected h σ X g⟫_ℂ := by
  let v := forward σ w.2.1.2.1 X
  have hi := p.finite_forward h hw σ X
  have he (u : UnitTorusL2) :
      Integrable (fun z => p.forwardMap h σ z X u) ((ν₀).restrict (h.safe (k₀))) :=
    (ContinuousLinearMap.apply ℂ UnitTorusL2 u).integrable_comp hi
  rw [← inner_conj_symm,expected,ContinuousLinearMap.integral_apply hi,
    ContinuousLinearMap.integral_apply hi,← integral_inner (he f),← integral_inner (he g),
    ← integral_conj]
  apply integral_congr_ae
  filter_upwards [h.symmetric_inserted hw v p.bound] with z hz
  rw [inner_conj_symm]
  exact sandwich_symmetric (h.contact p.bound p.arc) z v.2.1 hz f g

local notation "e" => torusOperatorMode 1

theorem expected_even (hw : ∀ᶠ u in 𝓝 w, s.Room u) (σ : ℝ) (X : Bloc) (k : Grid 4) :
    ⟪e (-k),p.expected h σ X (e (-k))⟫_ℂ = ⟪e k,p.expected h σ X (e k)⟫_ℂ := by
  let v := forward σ w.2.1.2.1 X
  have hi := p.finite_forward h hw σ X
  have he (u : UnitTorusL2) :
      Integrable (fun z => p.forwardMap h σ z X u) ((ν₀).restrict (h.safe (k₀))) :=
    (ContinuousLinearMap.apply ℂ UnitTorusL2 u).integrable_comp hi
  rw [expected,ContinuousLinearMap.integral_apply hi,
    ContinuousLinearMap.integral_apply hi,← integral_inner (he (e (-k))),← integral_inner (he (e k))]
  apply integral_congr_ae
  filter_upwards [h.symmetric_inserted hw v p.bound,h.tangentJet_eq hw p.bound v] with z hz ht
  have hr : PreservesReal (p.forwardMap h σ z X) := by
    refine sandwich_real (h.contact p.bound p.arc) z v.2.1 (h.real_inverse p.bound p.arc z)
      (D := h.tangentJet (k₀) z v) ?_
    rw [ht]
    exact h.jet_real v s.surface (k₀) z
  rw [← unitTorusL2Conjugation_mode,← hr,inner_unitTorusL2Conjugation,inner_conj_symm]
  exact sandwich_symmetric (h.contact p.bound p.arc) z v.2.1 hz _ _

theorem expected_projected [StandardBorelSpace Ω] [Nonempty Ω]
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hm : MovingProbes m)
    (σ : ℝ) (X : Bloc) : p.expected h σ X = Reading.projected (p.expected h σ X) :=
  Reading.diagonalize_real (p.expected_shift h hw hm σ X)
    (p.expected_symmetric h hw σ X) (p.expected_even h hw σ X)

end Shot
end Gauge
end Critical.Shield.Method.Vary
