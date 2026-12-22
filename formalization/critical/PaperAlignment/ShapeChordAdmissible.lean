import PaperAlignment.ShapeChordRay

/-! Local moments of the joint tangent, obtained from a.e. convergence
on the safe set and the global moment bound on physical secants. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordAdmissibleOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)


include hw in
theorem finite_velocity (v : Input) (l : ℝ) (hv : v.1 = 0)
    (hj : j ≤ F.grid.k) {n : ℕ} (hn : n ≠ 0) :
    MemLp (fun z => h.velocity v z (h.shapeJet φ ψ v l z) j) n ((ν₀).restrict (h.safe j)) := by
  obtain ⟨t,r,ht,ht',hr,ha⟩ := angular_ray hw v l
  let a := fun k => w + t k • v
  have hc : Chord t (fun k => (r k).val) (fun _ => r₀.val) r₀.val l := by
    rw [show (fun k => (r k).val) = (fun k => r₀.val + t k • l) from funext hr]
    exact Chord.directional _ (.of_forall ht) ht' tendsto_const_nhds
  have hb : Chord t a (fun _ => w) w v :=
    Chord.directional _ (.of_forall ht) ht' tendsto_const_nhds
  have he (k) : (a k).1 = w.1 := by simp [a,hv]
  let d := fun k z => (t k)⁻¹ • ((F.pinned (r k)).potentialAt j (a k) z -
    (F.pinned r₀).potentialAt j w z)
  have hy : ∀ᵐ z ∂(ν₀).restrict (h.safe j), Tendsto (fun k => d k z) atTop
      (𝓝 (h.velocity v z (h.shapeJet φ ψ v l z) j)) := by
    filter_upwards [ae_restrict_of_ae (shape_velocity (rᵦ := fun _ => r₀)
      h ha (fun _ => h) he (fun _ => rfl) hc hb hj),ae_restrict_mem (h.safe_meas hj)] with z hz hs
    exact (hz hs).vel
  have hm (k) : AEStronglyMeasurable (d k) ((ν₀).restrict (h.safe j)) :=
    ((((F.pinned (r k)).potential_meas j (a k)).sub
      ((F.pinned r₀).potential_meas j w)).const_smul (t k)⁻¹).aestronglyMeasurable
  have hi := ((inputFee_moment h v l hn).const_mul ((1+amplification m)^j)).restrict (h.safe j)
  refine hi.mono (aestronglyMeasurable_of_tendsto_ae atTop hm hy) ?_
  have hd (k) : ∀ᵐ z ∂(ν₀).restrict (h.safe j),
      ‖d k z‖ ≤ (1+amplification m)^j * inputFee h v l z :=
    ae_restrict_of_ae (history_change h (ha k) hv (hr k) (ht k) hj)
  filter_upwards [hy,ae_all_iff.mpr hd] with z hz hh
  exact (le_of_tendsto hz.norm (.of_forall hh)).trans (le_abs_self _)

end ShapeGauges
end Critical.Shield.Method.Vary
end