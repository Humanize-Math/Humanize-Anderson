import PaperAlignment.ShapeChordDifference
import PaperAlignment.ShapeChordFace

/-! AE directional secants of the true normalized scalar observation. -/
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

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y

theorem scalar_shape_limit (h : (F.pinned r₀).Room w) {l : ℝ}
    (ha : ∀ n, (F.pinned (rₐ n)).Room (b n+θ n • v))
    (hb : ∀ n, (F.pinned (rᵦ n)).Room (b n))
    (h₁ : ∀ n, (b n).1 = w.1) (h₂ : v.1 = 0)
    (hc : Chord θ (fun n => (rₐ n).val) (fun n => (rᵦ n).val) r₀.val l)
    (ht : Tendsto θ atTop (𝓝 0)) (hb' : Tendsto b atTop (𝓝 w)) :
    ∀ᵐ z ∂ν₀, z ∈ h.safe (k₀) →
    Tendsto (fun n => ((reroute p (rₐ n)).sample (b n+θ n • v) z -
      (reroute p (rᵦ n)).sample (b n) z)/θ n) atTop
      (𝓝 (p.differential w v (fun z => h.velocity v z (h.shapeJet φ ψ v l z) (k₀)) z)) := by
  let a := fun n => b n+θ n • v
  have hv : Chord θ a b w v := Chord.directional _ hc.ne ht hb'
  have he (n) : (a n).1 = w.1 := by simp [a,h₂,h₁ n]
  filter_upwards [shape_velocity h ha hb he h₁ hc hv p.bound] with z hz
  intro hs
  have hx := hz hs
  obtain ⟨hu,hj⟩ := state_continuity p z h hb hv.snd hx.snd v.2.1
  have hm := (state_continuity p z h ha hv.fst hx.fst v.2.1).1
  have ha' : Continuous (fun p : UnitTorusOperator × UnitTorusL2 => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hd := (ha'.tendsto _).comp (hx.vel.prodMk_nhds hu)
  have he' := (Complex.continuous_re.tendsto _).comp
    ((hj.add hd).inner (𝕜 := ℂ) hm)
  apply (he'.neg.div_const (refValue y^2)).congr'
  filter_upwards [hc.ne] with n hn
  exact (sample_difference (reroute p (rᵦ n)) (hb n) (ha n) hn z).symm

end ShapeGauges
end Critical.Shield.Method.Vary
end