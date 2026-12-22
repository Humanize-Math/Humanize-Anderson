import Critical.ClockDiagonalJet
import Critical.PivotRows

/-! The two physical observations are linear forms on the input
directions, even when the version chosen for the jet is only
linear almost everywhere on the regular samples. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance baseLinearFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)



namespace Shot
variable (p : g.Shot y) (h : g.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (g.grid.firstFace y)

def modeFactor (k : Grid 4) :=
  (Meter.refSum (radiusTime y) (kinetic w.2.1) k)^2 * (c₀).base^2

theorem speed_eq (v : Input) (D : (ℕ → Ω) → UnitTorusOperator) (k : Grid 4) (z : ℕ → Ω) :
    p.speedMode h v D k z = p.modeFactor h k * obs k (p.terminal h v D z) := by
  let e := torusOperatorMode 1 k
  change _ = _ * (⟪e,sandwich (c₀) z v.2.1 (D z) e⟫_ℂ).re
  rw [← inner_conj_symm,Complex.conj_re,sandwich_pairing,modeFactor,mul_assoc,
    mul_div_cancel₀ _ (sq_pos_of_pos (c₀).base_pos).ne',mul_neg,← neg_mul]
  rfl

variable (hw : ∀ᶠ u in 𝓝 w, g.Room u)

def modeRow (k : Grid 4) (z : ℕ → Ω) : Input →ₗ[ℝ] ℝ :=
  p.modeFactor h k • ((obs k).toLinearMap.comp (p.tangentMap h z))

include hw in
theorem modeRow_eq (v : Input) (k : Grid 4) :
    ∀ᵐ z ∂(ν₀).restrict (E₀), p.modeRow h k z v = p.actualMode h v k z := by
  filter_upwards [p.tangentMap_eq h hw v] with z hz
  change p.modeFactor h k * obs k (p.tangentMap h z v) = _
  rw [hz,actualMode,speed_eq]

include hw in
theorem modeRow_integrable (v : Input) (k : Grid 4) :
    Integrable (fun z => p.modeRow h k z v) ((ν₀).restrict (E₀)) :=
  ((obs k).integrable_comp (p.finite_tangent h hw v)).const_mul (p.modeFactor h k)

def physicalRow (k : Grid 4) : Input →ₗ[ℝ] ℝ where
  toFun v := ∫ z in (E₀), p.modeRow h k z v ∂ν₀
  map_add' u v := by
    simp only [map_add]
    exact integral_add (p.modeRow_integrable h hw u k) (p.modeRow_integrable h hw v k)
  map_smul' c v := by simp only [map_smul,RingHom.id_apply,integral_smul]

theorem physicalRow_eq (v : Input) (k : Grid 4) :
    p.physicalRow h hw k v = p.signedMode h v k :=
  integral_congr_ae (p.modeRow_eq h hw v k)

def centeredProbe (w : Input) (z : ℕ → Ω) :=
  p.observedMode 0 w z - ∫ u, p.observedMode 0 w u ∂ν₀

include hw in
theorem product_integrable (v : Input) :
    Integrable (fun z => p.centeredProbe w z * p.modeRow h 0 z v) ((ν₀).restrict (E₀)) := by
  obtain ⟨_,C,hC⟩ := Tangent.Match.constant_bound (c₀)
    (div_nonneg q.setup.bound g.startTime_pos.le) (fun z => h.bounded p.bound (restore W z))
  have hm := (p.mode_meas 0 w).sub (measurable_const (a:=∫ u, p.observedMode 0 w u ∂ν₀))
  refine (p.modeRow_integrable h hw v 0).bdd_mul hm.aestronglyMeasurable
    ⟨C + ‖∫ u, p.observedMode 0 w u ∂ν₀‖,fun z => ?_⟩
  refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
  rw [p.mode_eq 0 h]
  exact hC z

def productRow : Input →ₗ[ℝ] ℝ where
  toFun v := ∫ z in (E₀), p.centeredProbe w z * p.modeRow h 0 z v ∂ν₀
  map_add' u v := by
    simp only [map_add,mul_add]
    exact integral_add (p.product_integrable h hw u) (p.product_integrable h hw v)
  map_smul' c v := by
    simp only [map_smul,RingHom.id_apply,smul_eq_mul,
      mul_left_comm (p.centeredProbe w _) c,integral_const_mul]

theorem productRow_eq (v : Input) : p.productRow h hw v = p.pairedMode h v := by
  apply integral_congr_ae
  filter_upwards [p.modeRow_eq h hw v 0] with z hz
  exact congrArg (p.centeredProbe w z * ·) hz

end Shot
end Gauge
end Critical.Shield.Method.Vary
