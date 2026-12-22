import PaperAlignment.ShapeSweepJetChord

/-! Strict directional derivative with a moving origin of both coordinates.
The scale remains fixed. No differentiability outside the good set is used. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeSweepJetRegular : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open RealAxis (Controlled)
variable {y X Z σ l : ℝ} {f : Fourier → ℝ}

variable (p : (F.pinned r₀).Shot y) (h : (F.pinned r₀).Room w)

def potentialTrend (y : ℝ) (v : Input) (l : ℝ) (z : ℕ → Ω) :=
  h.velocity v z (h.shapeJet φ ψ v l z) (F.grid.firstFace y)

theorem regular_still (hσ : 0 < σ) (hf : Controlled Z f)
    (ha : ∀ n, (F.pinned (rₐ n)).Room (b n+θ n • v))
    (hb : ∀ n, (F.pinned (rᵦ n)).Room (b n))
    (hw : ∀ n, (b n).1 = w.1) (hv : v.1 = 0)
    (hc : Chord θ (fun n => (rₐ n).val) (fun n => (rᵦ n).val) r₀.val l)
    (hd : Chord θ (fun n => b n+θ n • v) b w v) :
    ∀ᵐ z ∂(ν₀).restrict (h.safe (F.grid.firstFace y)), Tendsto (fun n =>
      ((reroute p (rₐ n)).stillObserved σ f (b n+θ n • v) z -
       (reroute p (rᵦ n)).stillObserved σ f (b n) z)/θ n) atTop
      (𝓝 (p.stillJet σ f h v (potentialTrend h y v l) z)) := by
  have hw' (n) : (b n+θ n • v).1 = w.1 := by simp [hv,hw]
  filter_upwards [ae_restrict_of_ae (shape_velocity h ha hb hw' hw hc hd p.bound),
    ae_restrict_mem (h.safe_meas p.bound)] with z hz hs
  have he := joint_triple_chord h p.bound p.arc z ha hb hd (hz hs)
  have ht : ContDiffAt ℝ 1 (Lens.pinnedTest (-y) σ f)
      (Lens.triple (h.contact p.bound p.arc) z) :=
    Lens.pinned_smooth (h.contact p.bound p.arc) z h.near q.short hσ hf
  have hh := he.map (ht.hasStrictFDerivAt le_rfl)
  apply hh.vel.congr
  intro n
  rw [(reroute p (rₐ n)).pinned_eq hσ (ha n),(reroute p (rᵦ n)).pinned_eq hσ (hb n),
    div_eq_inv_mul]
  rfl

end ShapeGauges
end Critical.Shield.Method.Vary
end
