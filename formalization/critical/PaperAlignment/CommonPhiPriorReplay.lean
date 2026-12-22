import PaperAlignment.CommonPhiPriorJoint

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPriorReplayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix
open scoped ContinuousMap
open Alarm Selection
open scoped ComplexConjugate
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {α J D : ℝ} {M k : ℕ} {ha : 0 < α} {l : Direct.List} {E : ℕ → ℕ → ℝ}

variable {U : ℕ → ℕ → Finset ℕ}

/-- A joint upper tail stated solely on the original Gaussian coordinates. -/
def PhysicalJoint (k : ℕ) (D J : ℝ) (M : ℕ) (ha : 0 < α)
    (l : Direct.List) (E : ℕ → ℕ → ℝ) (U : ℕ → ℕ → Finset ℕ) : Prop :=
  ∀ j < k, ∀ hj : j < a.grid.k, ∀ i : Fin (a.grid.tiles j).n,
    ∀ r ≤ M, ∀ d ≤ M, (∀ u ∈ U r d, u+1 ≤ j) →
      let S := restore W ⁻¹' h.safe (j-(d+1))
      (P₀).real Sᶜ ≤ Real.exp (-(D+2)*n) →
      (P₀).real (S ∩ restore W ⁻¹' h.bankEvent ha J l hj i r (E r d) (U r d)) ≤
        Real.exp (-(D+14)*n)


variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem restored_bank (ha : 0 < α) (J : ℝ) (l : Direct.List)
    (i : Fin (a.grid.tiles j).n) (r d : ℕ) (b : ℝ) (U : Finset ℕ)
    (hU : ∀ u ∈ U, d ≤ u) :
    let k := j-(d+1)
    let X := h.bankEvent ha J l hj i r b U
    (P₀).real ((restore W ⁻¹' h.safe k) ∩ restore W ⁻¹' X) =
      (Q₀).real (h.safe k ∩ X) := by
  intro k X
  have hk : k ≤ a.grid.k := (Nat.sub_le _ _).trans hj.le
  unfold Measure.real
  apply congrArg ENNReal.toReal
  let S := h.safe k ∩ X
  have hS : MeasurableSet S := by
    refine (h.safe_meas hk).inter ?_
    have he : X = ⋂ u ∈ U, {z | b < h.probeExcess ha J l hj i r u z} := by
      ext z
      simp only [X,bankEvent,mem_setOf,mem_iInter]
    rw [he]
    exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (h.probe_measurable hj ha J l i r u)
  refine restored_event (a:=a) (i:=h.allowed.data.i) (φ:=φ) (j:=k) hS ?_
  rintro z z' he ⟨hz,hx⟩
  refine ⟨not_not.mp (fun hb => (h.unsafe_replay he.symm hb) hz),?_⟩
  intro u hu
  have hu' : j-(u+1) ≤ k := Nat.sub_le_sub_left (Nat.succ_le_succ (hU u hu)) j
  have he' : h.phase (j-(u+1)) z = h.phase (j-(u+1)) z' :=
    h.allowed.phiReplay hₐ z z' he hu'
  rw [← h.probe_replay hj ha J l i r u he']
  exact hx u hu

theorem physical_joint (hU : ∀ r d u, u ∈ U r d → d ≤ u)
    (hp : h.PhysicalJoint k D J M ha l E U) : h.JointTail k D J M ha l E U := by
  intro j hj hj' i r hr d hd hju S hs
  have hh := h.phiRestoredRisk ((Nat.sub_le j (d+1)).trans hj'.le)
  exact (h.restored_bank hj' ha J l i r d (E r d) (U r d) (hU r d)).symm.trans_le
    (hp j hj hj' i r hr d hd hju (hh.trans_le hs))

end PhiPlane
end Critical.Shield.Prescribed
