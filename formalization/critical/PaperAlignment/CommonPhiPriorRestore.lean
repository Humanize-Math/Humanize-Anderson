import PaperAlignment.CommonPhiPriorProbe

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPriorRestoreFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



theorem unsafe_replay {u v : Space Ω}
    (huv : m.data W φ h.allowed.data.i a.grid j u = m.data W φ h.allowed.data.i a.grid j v) :
    u ∈ (h.safe j)ᶜ → v ∈ (h.safe j)ᶜ := by
  rw [PhiPlane.safe,compl_compl]
  rintro (hc | hf)
  · left
    have he : Resampling.field φ (Seed.copy W 0) h.toPosition.data.i u =
      Resampling.field φ (Seed.copy W 0) h.toPosition.data.i v := congrFun huv 0
    simpa only [clip,changed,Set.mem_setOf,he] using hc
  · right
    obtain ⟨k,hk,hf⟩ := Set.mem_iUnion₂.mp hf
    apply Set.mem_iUnion₂.mpr
    refine ⟨k,hk,?_⟩
    have he : (h.stage k).V u = (h.stage k).V v := h.allowed.phiReplay hₐ u v huv
      (Finset.mem_range.mp hk).le
    have hu : (h.stage k).A u = (h.stage k).A v := by rw [Sample.A,Sample.A,he]
    simpa only [PhiPlane.fault,Gauge.Strike.zone,Set.mem_setOf,Probes.run,hu] using hf


variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem restored_excess (ha : 0 < α) (J : ℝ) (l : Direct.List)
    (i : Fin (a.grid.tiles j).n) (r u : ℕ) (b : ℝ) :
    let k := j-(u+1)
    let X := h.probeExcess ha J l hj i r u
    (P₀).real ((restore W ⁻¹' h.safe k) ∩ {z | b < X (restore W z)}) =
      (Q₀).real (h.safe k ∩ {z | b < X z}) := by
  intro k X
  have hk : k ≤ a.grid.k := (Nat.sub_le _ _).trans hj.le
  unfold Measure.real
  apply congrArg ENNReal.toReal
  let S := h.safe k ∩ {z | b < X z}
  have hS : MeasurableSet S := (h.safe_meas hk).inter
    (measurableSet_lt measurable_const (h.probe_measurable hj ha J l i r u))
  refine restored_event (a:=a) (i:=h.allowed.data.i) (φ:=φ) (j:=k) hS ?_
  rintro z z' he ⟨hz,hx⟩
  have he' : h.phase k z = h.phase k z' := h.allowed.phiReplay hₐ z z' he le_rfl
  refine ⟨?_,?_⟩
  · exact not_not.mp fun hb => (h.unsafe_replay he.symm hb) hz
  change b < h.probeExcess ha J l hj i r u z'
  rw [← h.probe_replay hj ha J l i r u he']
  exact hx

end PhiPlane
end Critical.Shield.Prescribed
