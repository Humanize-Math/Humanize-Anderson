import PaperAlignment.CommonPhiMoveFilter

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiMovePathFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable (hm : MovingProbes m) {y : UnitTorus} {z' : Space Ω}
  (hd : move y (m.data W φ h.allowed.data.i a.grid j z) =
    m.data W φ h.allowed.data.i a.grid j z')

theorem shifted_hamiltonian {k : ℕ}
    (hu : ∀ f, h.phase k z' (torusTranslationIsometry y f) =
      torusTranslationIsometry y (h.phase k z f)) :
    Transports y (h.layer k z) (h.layer k z') := by
  obtain ⟨hg,hk⟩ := h.allowed.phiSymbol hₐ k
  intro u
  change (h.stage k).ref.D (relocate y u) + h.phase k z' (relocate y u) =
    torusTranslationIsometry y ((h.stage k).ref.D u + h.phase k z u)
  change (h.stage k).ref.D = _ at hk
  rw [hk,transport_matrix hg y u,relocate_coe,hu,map_add]

include hd in
private theorem initial_shift (v : UnitTorusL2) :
    h.phase 0 z' (torusTranslationIsometry y v) =
      torusTranslationIsometry y (h.phase 0 z v) := by
  let i := h.allowed.data.i
  let c := h.allowed.data.c
  let Y := Resampling.field φ (Seed.copy W 0) i
  let V (u : Space Ω) := initialEffectivePotential B i.strength i.ε (c-1) (Y u)
  have he : Record.Point.translateField y (Y z) = Y z' := congrFun hd 0
  have hh : V z' = torusTranslateOperator y (V z) := by
    unfold V initialEffectivePotential
    rw [torusTranslateOperator_multiplication,←he]
    rfl
  change (-V z') (torusTranslationIsometry y v) = torusTranslationIsometry y ((-V z) v)
  rw [ContinuousLinearMap.neg_apply,ContinuousLinearMap.neg_apply,hh,
    torusTranslateOperator_apply,LinearIsometryEquiv.symm_apply_apply,map_neg]

include hd hm in
theorem phase_shift {k : ℕ} (hk : k ≤ j) :
    ∀ f, h.phase k z' (torusTranslationIsometry y f) =
      torusTranslationIsometry y (h.phase k z f) := by
  induction k with
  | zero => exact h.initial_shift z hd
  | succ k ih =>
    have hk' := Nat.le_of_succ_le hk
    have hu := ih hk'
    have hmask := h.mask_shift z hm hk' hd (h.shifted_hamiltonian z hu)
    intro f
    rw [h.evolve,h.evolve,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
      hu,insertion_shift y hmask,map_add]

include hd hm in
theorem resolved_shift (v : UnitTorusL2) :
    (h.preFace hj).resolved z' (torusTranslationIsometry y v) =
      torusTranslationIsometry y ((h.preFace hj).resolved z v) := by
  let p := h.medium z j hj
  let r := h.medium z' j hj
  have ht := h.shifted_hamiltonian z (h.phase_shift z hm hd le_rfl)
  let u : UnitTorusDomain := ⟨p.step.R v,p.step.eqn.inDomain _⟩
  have hh : Local.op (α₀) (h.layer j z) (τ) u = v := p.step.eqn.apply_inverse v
  have he : Local.op (α₀) (h.layer j z') (τ) (relocate y u) = torusTranslationIsometry y v := by
    conv_rhs => rw [← hh]
    rw [Local.op_apply,Local.op_apply,ht u,relocate_coe,transport_corr _ y p.step.pos,map_add]
  rw [← h.medium_readout hj z,← h.medium_readout hj z']
  exact (congrArg r.step.R he.symm).trans
    ((r.step.eqn.inverse_apply _).trans (relocate_coe y u))

end PhiPlane
end Critical.Shield.Prescribed
