import PaperAlignment.ShapeChordMarked

/-! All Fourier probes along a shape displacement, with one common
reference matrix for the physical Hamiltonians being compared. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 430000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

open Shield.Reset LinearFlow
local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
local notation "t₀" => RealAxis.HeatSymbol.time (-y)
variable (h : (F.pinned r₀).Room w)
local notation "c₀" => h.contact p.bound p.arc
variable (U : Shield.Reset.Reference (h.contact p.bound p.arc))

def modeRate (v : Input) (l : ℝ) (k : Grid 4) :=
  markedResponse p h U v (fun z => h.velocity v z (h.shapeJet φ ψ v l z) (k₀)) k

variable {l : ℝ} (ha : ∀ n, (F.pinned (rₐ n)).Room (w + θ n • v))
  (V : ∀ n, Shield.Reset.Reference ((ha n).contact (reroute p (rₐ n)).bound (reroute p (rₐ n)).arc))
  (hG : ∀ n, (V n).G = U.G) (h₂ : v.1 = 0)
  (hc : Chord θ (fun n => (rₐ n).val) (fun _ => r₀.val) r₀.val l)
  (ht : Tendsto θ atTop (𝓝 0))

def modeDiff (k : Grid 4) (n : ℕ) (z : ℕ → Ω) :=
  (markedMode (reroute p (rₐ n)) (ha n) (V n) k z - markedMode p h U k z)/θ n

include hG h₂ hc ht in
theorem mode_limit (k : Grid 4) :
    ∀ᵐ z ∂ν₀, z ∈ h.safe (k₀) →
    Tendsto (fun n => modeDiff p h U ha V k n z) atTop (𝓝 (modeRate p h U v l k z)) := by
  let a := fun n => w + θ n • v
  have hv : Chord θ a (fun _ => w) w v :=
    Chord.directional _ hc.ne ht tendsto_const_nhds
  have h₁ (n) : (a n).1 = w.1 := by simp [a,h₂]
  filter_upwards [shape_velocity (rᵦ := fun _ => r₀) h ha (fun _ => h) h₁ (fun _ => rfl)
    hc hv p.bound] with z hz
  intro hs
  let f := markedState p h U k z
  let D := fun n => (θ n)⁻¹ • ((F.pinned (rₐ n)).potentialAt (k₀) (a n) z -
    (F.pinned r₀).potentialAt (k₀) w z)
  let X := fun n => kineticJet v.2.1 f + D n (f:UnitTorusL2)
  have he : Continuous (fun H : Op => H (f:UnitTorusL2)) :=
    continuous_id.clm_apply continuous_const
  have hx : Tendsto X atTop (𝓝 (kineticJet v.2.1 f +
      h.velocity v z (h.shapeJet φ ψ v l z) (k₀) (f:UnitTorusL2))) :=
    ((he.tendsto _).comp (hz hs).vel).const_add _
  have hu := Wave.secant (S:=fun n => (V n).R z) (F:=f) (e:=torusOperatorMode 1 k) (H:=(t₀)/(β/2)) ht hc.ne hx
    (.of_forall fun n => (V n).bound z)
    (.of_forall fun n => marked_symmetric (reroute p (rₐ n)) (ha n) (V n) z)
    (hc.ne.mono fun n hn => mode_step p h U (ha n) (V n) (hG n) hn k z)
  unfold modeRate markedResponse
  rw [neg_mul,← mul_neg]
  refine (hu.const_mul ((Reference.coefficient (t₀) U.G k)^2)).congr' ?_
  filter_upwards with n
  dsimp only [modeDiff,markedMode,Meter.diagonal]
  rw [hG n,sub_sub_sub_cancel_right,← mul_sub,mul_div_assoc]
  rfl

end ShapeGauges
end Critical.Shield.Method.Vary
end