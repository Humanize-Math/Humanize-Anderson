import PaperAlignment.CommonPhiDelayedDirection
import Critical.AlarmAlignBody

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiDelayedDecodeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "μ" => Method.supply P
local notation "Q₀" => normalProduct (Seed.product P)

open Tangent.Match Lifts
open Alarm Method
open scoped ScoreNoise ContinuousMap ENNReal
open Tangent.Cylindrical
set_option synthInstance.maxHeartbeats 150000
local instance commonPhiDelayedDecodeRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonPhiDelayedDecodeRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

attribute [local instance] AnchorSite.Terminal.meas
set_option maxRecDepth 3400


namespace MovingCap
local notation "Args" => (ℝ × State) × MatrixData

private theorem matrix_data (Q : MatrixData) :
    AnchorSite.coordinates (G (0,0,Q)) = Q := by
  let e := Fintype.equivFinOfCardEq (by decide : Fintype.card Record.Upper = 10)
  funext k
  let p := e.symm k
  have he : Trajectory.Body.index p.1.1 p.1.2 = k := by
    have hg : (⟨(min p.1.1 p.1.2,max p.1.1 p.1.2),min_le_max⟩ : Record.Upper) = p :=
      Subtype.ext (Prod.ext (min_eq_left p.2) (max_eq_right p.2))
    exact (congrArg e hg).trans (e.apply_symm_apply k)
  change (1:KineticMatrix) p.1.1 p.1.2 + Q (Trajectory.Body.index p.1.1 p.1.2) -
    (1:KineticMatrix) p.1.1 p.1.2 = _
  rw [he,add_sub_cancel_left]

/-- The state stores q rather than its square root. -/
def trueState (z : Args) : State := (z.1.2.1,Real.sqrt z.1.2.2.1,z.1.2.2.2)

theorem true_inside {z : Args} (hz : z ∈ admissible a) :
    Inside z.1.1 (trueState z) := by
  have hh := hz.2.self_of_nhds.inside
  change Inside (- -z.1.1) (trueState z) at hh
  rwa [neg_neg] at hh

def decode (z : Args) (hz : 0 < z.1.1) := (record hz (trueState z)).i

theorem decoded {z : Args} (hz : z ∈ admissible a) (hp : 0 < z.1.1) :
    let i := decode z hp
    let x := trueState z
    let y := center i z.1.2.1 (G x)
    i.length = z.1.1 ∧ (coupling i.strength i.ε)^2 = z.1.2.2.1 ∧
    z = (AnchorSite.parameters i y,AnchorSite.coordinates (G (0,0,z.2))) := by
  intro i x y
  have hl : i.length = z.1.1 := record_length _ _
  have hq : coupling i.strength i.ε = x.2.1 := (values hp x (true_inside hz)).2.1
  have he : (coupling i.strength i.ε)^2 = z.1.2.2.1 := by
    rw [hq]
    exact Real.sq_sqrt hz.1.1.le
  have hxy : y = x := Trajectory.Body.state_eq rfl hq (center_matrix (Trajectory.Body.symm _))
  refine ⟨hl,he,?_⟩
  rw [hxy,matrix_data,AnchorSite.parameters,hl,←hq,he]
  rfl

/-- Actual strip constraints written entirely in the chart coordinates. -/
def strip (n Cₘ : ℝ) : Set Args := {z |
  z.1.1 ∈ Set.Icc n (n+1) ∧ ‖z.2‖ ≤ 1/128 ∧
  |z.1.2.1-1| < Cₘ*z.1.2.2.1*Real.exp (2*z.1.1)}

theorem decoded_site {A x₀ Cₘ : ℝ} {z : Args}
    (hz : z ∈ admissible a) (hb : z ∈ physical a A x₀)
    (hs : z ∈ strip n Cₘ) (hp : 0 < z.1.1) :
    Delayed.Site a A x₀ Cₘ (decode z hp) z.1.2.1 (G (0,0,z.2)) (G (trueState z)) := by
  obtain ⟨hl,hq,he⟩ := decoded hz hp
  refine ⟨by rw [hl]; exact hs.1,Trajectory.Body.cube _ hs.2.1,Trajectory.Body.symm _,
    Trajectory.Body.symm _,?_,he ▸ hb⟩
  rw [hq,inv_pow,←one_div,Seed.inv_sq,hl]
  exact hs.2.2

end MovingCap
end Critical.Shield.Prescribed
