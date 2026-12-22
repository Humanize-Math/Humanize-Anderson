import PaperAlignment.DampedPinned
import Critical.TransitFreezeRegular

/-! The detector is read from the actual damped inverse. Secants can move their base. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance scalarGaugeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent
namespace Shot
variable (p : s.Shot y) (σ : ℝ) (f : UnitTorusL2)

open Classical in
def detector (w : Input) (z : ℕ → Ω) :=
  if h : s.Room w then Lens.Scalar.test f ((h.seen p.bound p.arc).atDamping σ z) else 0

def detectorJet (h : s.Room w) (v : Input) (D : (ℕ → Ω) → Operator) (z : ℕ → Ω) :=
  fderiv ℝ (Lens.Scalar.pinned (-y) σ f) (Lens.triple (h.contact p.bound p.arc) z)
    (h.trend (-y) v (D z))

def detectorMean (w : Input) := ∫ z, p.detector σ f w z ∂ν₀

theorem detector_eq (h : s.Room w) (z : ℕ → Ω) :
    p.detector σ f w z = Lens.Scalar.test f ((h.seen p.bound p.arc).atDamping σ z) := by
  rw [detector,dif_pos h]

variable {σ}

theorem detector_mean (h : s.Room w) : p.detectorMean σ f w =
    Trajectory.FirstContact.M (Seed.product P)
      (fun z => ⟪f,(h.seen p.bound p.arc).atDamping σ z f⟫_ℂ) := by
  unfold detectorMean
  simp_rw [p.detector_eq _ _ h]
  rfl

theorem detector_integrable (hs : 0 < σ) (w : Input) :
    Integrable (p.detector σ f w) ν₀ := by
  by_cases h : s.Room w
  · have hh := H_integrable (Seed.product P)
      (Z := fun z => Lens.Scalar.entry f ((h.seen p.bound p.arc).atDamping σ z))
      (((Lens.Scalar.entry f).measurable.comp
        ((h.seen p.bound p.arc).atDamping_measurable σ)).aemeasurable)
      (.of_forall fun z => Lens.Scalar.upper f _ z hs)
    exact hh.congr (.of_forall fun z => (p.detector_eq σ f h z).symm)
  exact (integrable_const (0:ℝ)).congr (.of_forall fun z => by rw [detector,dif_neg h])

theorem detector_pin (hσ : 0 < σ) (h : s.Room w) (z : ℕ → Ω) :
    p.detector σ f w z =
      Lens.Scalar.pinned (-y) σ f (Lens.triple (h.contact p.bound p.arc) z) := by
  have he : (h.seen p.bound p.arc).atDamping σ z =
      Lens.terminal (-y) σ (Lens.triple (h.contact p.bound p.arc) z) :=
    (Lens.terminal_damp (h.contact p.bound p.arc) z h.near q.short hσ).2
  rw [p.detector_eq σ f h,Lens.Scalar.pinned,Function.comp_apply,he]

theorem detector_regular {E : Set (ℕ → Ω)} {D : (ℕ → Ω) → Operator}
    (hσ : 0 < σ)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hd : s.Differential (s.grid.firstFace y) w v E D)
    (a : ℕ → Input × ℝ) (ha : Tendsto a atTop (offsets w)) :
    ∀ᵐ z ∂(ν₀).restrict E, Tendsto (fun n => Tangent.change (p.detector σ f) v (a n) z) atTop
      (𝓝 (p.detectorJet σ f hw.self_of_nhds v D z)) := by
  have hb : Tendsto (fun n => (a n).1) atTop (𝓝 w) := offsets_base.comp ha
  have hm : Tendsto (fun n => (a n).1+(a n).2 • v) atTop (𝓝 w) := (offsets_move v).comp ha
  have ht : Tendsto (fun n => (a n).2) atTop (𝓝 0) :=
    (continuous_snd.tendsto (w,(0:ℝ))).comp (ha.mono_right nhdsWithin_le_nhds)
  have hn : ∀ᶠ n in atTop, (a n).2 ≠ 0 := ha.eventually self_mem_nhdsWithin
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hm.eventually hw).and (hb.eventually hw))
  let l (n : ℕ) := n+N
  have hl : Tendsto l atTop atTop := tendsto_add_atTop_nat N
  let b (n : ℕ) := (a (l n)).1
  let θ (n : ℕ) := (a (l n)).2
  have hx (n : ℕ) : s.Room (b n+θ n • v) := (hN (l n) (Nat.le_add_left _ _)).1
  have hy (n : ℕ) : s.Room (b n) := (hN (l n) (Nat.le_add_left _ _)).2
  have ch : Chord θ (fun n => b n+θ n • v) b w v :=
    Chord.directional v (hl.eventually hn) (ht.comp hl) (hb.comp hl)
  filter_upwards [hd a ha,ae_restrict_of_ae (continuous_seq p.bound hw hb),
    ae_restrict_of_ae (continuous_seq p.bound hw hm)] with z hz h₁ h₂
  have he := triple_chord hw.self_of_nhds p.bound p.arc z hx hy ch (D := D z)
    ⟨ch.ne,h₂.comp hl,h₁.comp hl,hz.comp hl⟩
  have hs : ContDiffAt ℝ 1 (Lens.Scalar.pinned (-y) σ f)
      (Lens.triple (hw.self_of_nhds.contact p.bound p.arc) z) :=
    Lens.Scalar.smooth f (hw.self_of_nhds.contact p.bound p.arc) hw.self_of_nhds.near q.short hσ z
  have hh := he.map (hs.hasStrictFDerivAt le_rfl)
  apply (tendsto_add_atTop_iff_nat N).mp
  apply hh.vel.congr
  intro n
  change _ = (p.detector σ f (b n+θ n • v) z - p.detector σ f (b n) z) / θ n
  rw [p.detector_pin f hσ (hx n),p.detector_pin f hσ (hy n),div_eq_inv_mul]
  rfl

end Shot
end Gauge
end Critical.Shield.Method.Vary
