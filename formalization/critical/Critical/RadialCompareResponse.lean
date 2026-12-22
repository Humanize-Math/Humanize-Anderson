import Critical.RadialCompareRead
import Critical.StripAlong

/-! A common formulation of the fixed-reference inverse on a gauge.
The initial field and every activated correction remain unchanged. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ} {R c : ℝ} {x : Trajectory.Body} {j : ℕ} {t : ℝ}
open MeanPath
local notation "State" => Trajectory.Body



variable (s : Gauge W φ m B N)

open Classical in
def fixedResponse (x : State) (j : ℕ) (t : ℝ) : (ℕ → Ω) → UnitTorusOperator :=
  if h : Face (s.sample x) t j ∧ Principal (record s.pos x).kinetic then
    let u := (s.mesh x).onArc h.1.bound h.1.inside
    let y := m.physicalContact W φ q (record s.pos x) (s.mesh x) (s.start x) u
      (s.fits_at x) h.2 s.step
    y.fixedG
  else 0

def corrected (x : State) (j : ℕ) (t : ℝ) (z : ℕ → Ω) :=
  (Along.snapshot W (s.sample x) j).V z + Screen.iso.L (-t)

theorem read_response (hi : Face (s.sample x) t j) (hp : Principal (record s.pos x).kinetic) :
    let e := torusOperatorMode 1 (0:Grid 4)
    let k := cutoffGreenSymbol (Real.exp t^2) 1
    s.read x j t = ((∫ z, (⟪e,s.fixedResponse x j t z e⟫_ℂ).re
      ∂(Seed.product P : Measure (ℕ → Ω))) - k)/k^2 := by
  rw [s.read_eq hi hp,fixedResponse,dif_pos (And.intro hi hp)]
  have he : Real.exp t^2 = RealAxis.HeatSymbol.time (-t) := by
    rw [RealAxis.HeatSymbol.time,neg_neg]
  simp only [he]
  rfl

theorem response_spec (hN : 1/Real.sqrt N ≤ β/256)
    (hx : Trajectory.Body.Safe β J N x) (hi : Face (s.sample x) t j) :
    Measurable (s.fixedResponse x j t) ∧
      ∀ z, IsDomainInverse ((record s.pos x).kinetic.D +
        (s.corrected x j t z).toLinearMap.comp UnitTorusDomain.subtype) (s.fixedResponse x j t z) ∧
      ‖s.fixedResponse x j t z‖ ≤ (Real.exp t)^2/(β/2) := by
  have hp := Trajectory.Body.principal s.pos x hx s.large
  have hG : matrixCube (record s.pos x).G (β/256) := by
    rw [(values s.pos x hx.toInside).2.2]
    exact Trajectory.Body.cube x (hx.small.trans hN)
  let u := (s.mesh x).onArc hi.bound hi.inside
  let y := m.physicalContact W φ q (record s.pos x) (s.mesh x) (s.start x) u
    (s.fits_at x) hp s.step
  have hn : Screen.Near y.a β :=
    matrixHeat_near (matrixCube_of_upper (record s.pos x).symm (record s.pos x).cube)
      q.setup.beta hG
  have he : s.fixedResponse x j t = y.fixedG := by
    rw [fixedResponse,dif_pos (And.intro hi hp)]
  rw [he]
  refine ⟨y.fixed_measurable hn q.setup.short,fun z => ?_⟩
  have hs : y.S = Real.exp t^2 := by
    change Real.exp (- -t)^2 = _
    rw [neg_neg]
  have hD : y.b.ref.D = (record s.pos x).kinetic.D := y.principal.trans
    (matrixKinetic_eq_heat (matrixCube_of_upper (record s.pos x).symm
      (record s.pos x).cube)).symm
  have he' : (record s.pos x).kinetic.D +
      (s.corrected x j t z).toLinearMap.comp UnitTorusDomain.subtype = y.fixedOp z := by
    ext v : 1
    rw [Contact.fixedOp,RealAxis.HeatSymbol.screened_apply,Sample.apply,hD,add_assoc]
    rfl
  rw [he',← hs]
  exact y.fixed_spec hn q.setup.short z

end Critical.Shield.Method.Vary.Gauge
