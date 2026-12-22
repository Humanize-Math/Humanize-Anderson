import PaperAlignment.ShapeChordMesh
import PaperAlignment.ShapeChordCompose
import PaperAlignment.ShapeChordPosition

/-! Initial shape estimate on a single common mesh. The terminal
sandwich here has the bare insertion at stage zero. The derivative
of the positive updates is a separate term. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
open Tangent Tangent.Match Tangent.Radii Tangent.Origin TwoLoop.Physical
open Room Outer RollingNoise.Six Outer.Residual.Touch
open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P

theorem shape_first (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), β ≤ 10*q.δ →
    ∀ J : ℝ, ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ N in atTop, ∀ A ≥ N, ∃ H : ShapeGauges W φ ψ m B A,
    ∀ {u : ℝ} (hu' : u ∈ Icc (0:ℝ) 1) {θ : ℝ} {w : Input}
    (h : (H.chart u hu').Room w) (p : Fit N A θ), w ∈ Plate β J A →
    let r := (H.chart u hu').scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := H.grid.firstFace (Real.log σ)
    h.Activation j (Real.exp (-β*A)) →
    ∀ (v : Input) (l : ℝ),
    Paired (ν₁) (h.safe j) (h.contact r.bound r.arc) (r.terminal h v (h.shapeJet φ ψ v l))
      (4*(graphPrice R*‖kinetic v.2.1‖ + (|σ^2*v.2.1.1| * (R*R)
        + |v.2.1.2.1| * pairPrice R R + |l| * (pairPrice R R*(h.data.g*N^(-1/50:ℝ)))))) := by
  filter_upwards [ShapeGauges.exists_large (β:=β) W φ ψ] with B he
  intro q m hd J
  obtain ⟨T,ht⟩ := eventually_atTop.mp (he q m hd)
  obtain ⟨C,R,hC,hR,hr⟩ := shape_flight_ready W φ ψ m B J hu
  refine ⟨R,hC.trans hR,?_⟩
  filter_upwards [hr,eventually_ge_atTop T] with N hf hN A hA
  obtain ⟨H⟩ := ht A (hN.trans hA)
  refine ⟨H,?_⟩
  intro u hu' θ w h p hp r σ j ha v l
  unfold j at ha ⊢
  rw [← H.shared u hu'] at ha ⊢
  obtain ⟨k,_⟩ := hf hu' h p hp ha
  have he := k.paired v l
  rw [k.time,div_eq_mul_inv,Tangent.Origin.square (zero_lt_one.trans p.positive)] at he
  exact he

end Critical.Shield.Method.Vary.Gauge.Shot
end