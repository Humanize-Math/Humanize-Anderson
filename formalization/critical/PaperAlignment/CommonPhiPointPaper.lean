import PaperAlignment.CommonPhiPointMotion
import PaperAlignment.CommonPhiPointFull

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiPointPaperFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}


open Method Alarm
open Tangent.Match Lifts
namespace FrozenMatrix
variable {Q : ℝ} {M' : KineticMatrix}

local notation "Args" => (ℝ × State) × MatrixData
variable {c : ℝ} {M D : KineticMatrix}

variable [StandardBorelSpace Ω] [Nonempty Ω]
/-- The order d = 70 is one allowable choice. The uniform estimate is
available on each strip simultaneously for all compact sets and all
finite families of tests in the given ball. -/
theorem point_paper (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hβ : β ≤ 1/100)
    {θ E J : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1/5000) (hE : 0 ≤ E) (d : ℕ) {Cₘ : ℝ} (hₘ : 0 < Cₘ)
    (hB : 0 ≤ m.width.B) (d₀ : Direct.List) (hJ : 1 ≤ J)
    (hδ : J*(8*(10*q.setup.δ)*(2*m.H+1)) < 1)
    (l : Direct.List) {A x₀ : ℝ} (hA : 0 < A) (hx : 0 < x₀) (hx' : x₀ ≤ 1/3)
    (hm : Delayed.VarianceLimit W φ m A x₀ Cₘ J hB d₀)
    (hv : Delayed.RadiusVariationLimit W φ m A x₀ Cₘ l hB d₀) :
    ∀ᶠ C : ℝ in atTop,
    ∀ᶠ b : ℕ in atTop, let m := Selection.method hB d₀ b m
    ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m B n),
    (∀ (L c Q : ℝ) (M D : KineticMatrix) (h : Window n Cₘ x₀ L c Q M D),
      let hL := a.pos.trans_le h.length.1
      Cap a A hL h.positive c M D →
      MeasuredExpansion a hβ θ C (cutoff hL h.positive) c D M) →
    let hj := (terminal_spec a hβ).1
    let hs := (terminal_spec a hβ).2
    ∀ K : Set Args, IsCompact K → (∀ z ∈ K, CompactPoint (N:=n) a A x₀ Cₘ z) →
    (∃ η > 0, Metric.cthickening η K ⊆ MovingCap.expanded a A x₀) ∧
    (∀ f, ContinuousOn (MovingCap.monitor hj hs (((n:ℝ)^d)⁻¹) f) K) ∧
    ∀ F : Finset UnitTorusL2, (∀ f ∈ F, ‖f‖ ≤ E) →
      Motion hj hs F K θ (MovingCap.enlarged C) d := by
  filter_upwards [point_bundle W φ m hβ hθ hs hE d hₘ hB d₀ hJ hδ l hA hx' hm hv,
    eventually_ge_atTop (0:ℝ)] with C hC hpos
  filter_upwards [hC] with b hb
  let m' := Selection.method hB d₀ b m
  filter_upwards [hb] with B hB'
  filter_upwards [hB',phi_moving_strip W φ m' B,
    tendsto_natCast_atTop_atTop.eventually (Gauge.account W φ m' B)] with n hn hN hX
  intro a hu hj hs K hK hkw
  have hh (z) (hz : z ∈ K) : z ∈ MovingCap.admissible a ∧ z ∈ MovingCap.physical a A x₀ ∧
      z ∈ MovingCap.viable a C θ E d := by
    obtain ⟨L,c,Q,M,D,h,rfl,hcap⟩ := hkw z hz
    obtain ⟨_,hi,hp⟩ := hn a L c Q M D h
    obtain ⟨hph,hv⟩ := hp hcap
    exact ⟨hi,hph,(hv (hu L c Q M D h hcap)).1⟩
  have hi : K ⊆ MovingCap.admissible a := fun z hz => (hh z hz).1
  have hp : K ⊆ MovingCap.physical a A x₀ := fun z hz => (hh z hz).2.1
  have hvi : K ⊆ MovingCap.viable a C θ E d := fun z hz => (hh z hz).2.2
  obtain ⟨_,_,he⟩ := (hN a).2 A hA x₀ hx K hK hi
  rw [Set.inter_eq_self_of_subset_left hp] at he
  have hna := a.pos
  exact ⟨he,fun f => (MovingCap.monitor_continuous hj hs (hX a)
    (σ:=((n:ℝ)^d)⁻¹) (by positivity) f).mono hi,
    fun D hD => motion_of_field hj hs (MovingCap.field_on (hX a) hpos hK hi hvi D hD _ _)⟩

#print axioms outer_mass
#print axioms point_full
#print axioms point_paper
end FrozenMatrix
end Critical.Shield.Prescribed
