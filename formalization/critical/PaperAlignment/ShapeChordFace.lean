import PaperAlignment.ShapeChordHistory
import PaperAlignment.ShapeChordFull

/-! The recomputed potential has the stated secant on the good histories.
The first-face estimate includes the full positive-update variation. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 980000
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

variable (h : (F.pinned r₀).Room w) (hj : j < F.grid.k) (z : ℕ → Ω)
local notation "τ" => F.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem shape_velocity {l : ℝ} (ha : ∀ n, (F.pinned (rₐ n)).Room (a n))
    (hb : ∀ n, (F.pinned (rᵦ n)).Room (b n))
    (h₁ : ∀ n, (a n).1 = w.1) (h₂ : ∀ n, (b n).1 = w.1)
    (hc : Chord θ (fun n => (rₐ n).val) (fun n => (rᵦ n).val) r₀.val l)
    (hv : Chord θ a b w v) (hj : j ≤ F.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ h.safe j →
    Chord θ (fun n => (F.pinned (rₐ n)).potentialAt j (a n) z)
      (fun n => (F.pinned (rᵦ n)).potentialAt j (b n) z)
      ((F.pinned r₀).potentialAt j w z) (h.velocity v z (h.shapeJet φ ψ v l z) j) := by
  have he (n) : (ha n).data.i.ε = h.data.i.ε := by
    simp only [Room.data,record_scale,h₁ n]
  have hf (n) : (hb n).data.i.ε = h.data.i.ε := by
    simp only [Room.data,record_scale,h₂ n]
  have ht := Room.shape_initial φ ψ r₀.property (fun n => (rₐ n).property)
    (fun n => (rᵦ n).property) (s := F.pinned r₀)
    (u := fun n => F.pinned (rₐ n)) (r := fun n => F.pinned (rᵦ n)) h ha hb he hf hc hv
  filter_upwards [ht] with z hz
  intro hs
  exact joint_velocity_chord h z ha hb hv (hz (h.safe_good hs).1) hj (h.safe_good hs).2

end ShapeGauges
end Critical.Shield.Method.Vary
end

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

theorem shape_first_full (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), β ≤ 10*q.δ →
    ∀ J : ℝ, ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ N in atTop, ∀ A ≥ N, ∃ H : ShapeGauges W φ ψ m B A,
    ∀ (u : Icc (0:ℝ) 1) {θ : ℝ} {w : Input}
    (h : (H.pinned u).Room w) (p : Fit N A θ), w ∈ Plate β J A →
    let r := (H.pinned u).scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := H.grid.firstFace (Real.log σ)
    h.Activation j (Real.exp (-β*A)) →
    ∀ (v : Input) (l : ℝ),
    Paired (ν₁) (h.safe j) (h.contact r.bound r.arc) (r.shapeResponse h φ ψ v l)
      (4*((graphPrice R+1)*‖kinetic v.2.1‖ + (|σ^2*v.2.1.1| * (R*R+1)
        + |v.2.1.2.1| * (Start.pairPrice R R+1) + |l| * ((Start.pairPrice R R+1)*(h.data.g*N^(-1/50:ℝ)))))) := by
  filter_upwards [ShapeGauges.exists_large (β:=β) W φ ψ] with B he
  intro q m hd J
  obtain ⟨T,ht⟩ := eventually_atTop.mp (he q m hd)
  obtain ⟨C,R,hC,hR,hr⟩ := shape_flight_ready W φ ψ m B J hu
  refine ⟨R,hC.trans hR,?_⟩
  filter_upwards [hr,chord_zone W m B hu,eventually_ge_atTop T] with N hf hz hN A hA
  obtain ⟨H⟩ := ht A (hN.trans hA)
  refine ⟨H,?_⟩
  intro u θ w h p hp r σ j ha v l
  obtain ⟨k,_⟩ := hf (u:=u.val) u.property h p hp ha
  have he := k.response_bound (hz h p ha) v l
  rw [k.time,div_eq_mul_inv,Tangent.Origin.square (zero_lt_one.trans p.positive)] at he
  exact he

end Critical.Shield.Method.Vary.Gauge.Shot
end