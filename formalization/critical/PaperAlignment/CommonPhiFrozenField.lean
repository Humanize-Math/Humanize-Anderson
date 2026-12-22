import PaperAlignment.CommonPhiFrozenPair

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiFrozenFieldFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {A Cₘ x₀ θ E C J α : ℝ} {N b d : ℕ}

def Fields (a : Gauge W φ m B N) (hβ : β ≤ 1/100)
    (θ C E A Cₘ x₀ : ℝ) (d : ℕ) : Prop :=
    let hj := (terminal_spec a hβ).1
    let hs := (terminal_spec a hβ).2
    ∀ K : Set Args, IsCompact K → (∀ z ∈ K, CompactPoint (N:=N) a A x₀ Cₘ z) →
    (∃ η > 0, Metric.cthickening η K ⊆ MovingCap.expanded a A x₀) ∧
    (∀ f, ContinuousOn (MovingCap.monitor hj hs (((N:ℝ)^d)⁻¹) f) K) ∧
    ∀ F : Finset UnitTorusL2, (∀ f ∈ F, ‖f‖ ≤ E) →
      Motion hj hs F K θ (MovingCap.enlarged C) d

/-- On the same frozen scheme and with the same constants, joint estimates
at strictly capped points suffice for both directions and smooth fields. -/
theorem frozen_field (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hβ : β ≤ 1/100)
    {θ E J α : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1/5000) (hE : 0 ≤ E) (d : ℕ) (hA : 0 < A) (hx : 0 < x₀) (hx' : x₀ ≤ 1/4) {Cₘ : ℝ} (hₘ : 0 < Cₘ)
    (hB : 0 ≤ m.width.B) (d₀ : Direct.List) (hJ : 1 ≤ J)
    (hδ : J*(8*(10*q.setup.δ)*(2*m.H+1)) < 1)
    (ha : 0 < α) (l : Direct.List) (Z : ℕ → ℕ → ℝ)
    (U : ℕ → ℕ → Finset ℕ) (hU : ∀ i j u, u ∈ U i j → j ≤ u)
    (hne : ∀ i j, (U i j).Nonempty)
    (small : ∀ i, Tendsto (Z i) atTop (𝓝 0)) :
    ∀ᶠ C : ℝ in atTop,
    ∀ᶠ b : ℕ in atTop, let m := Selection.method hB d₀ b m
    ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m B n),
    TrialBounds a hβ θ C J A Cₘ x₀ b ha l Z U →
    Directions a hβ θ C E A Cₘ x₀ d ∧ Fields a hβ θ C E A Cₘ x₀ d := by
  filter_upwards [frozen_pair W φ m hβ hθ hs hE d A hx' hₘ hB d₀ hJ hδ ha l Z U hU hne small,
    eventually_ge_atTop (0:ℝ)] with C hC hpos
  filter_upwards [hC] with b hb
  let m' := Selection.method hB d₀ b m
  filter_upwards [hb] with B hB'
  filter_upwards [hB',phi_moving_strip W φ m' B,
    tendsto_natCast_atTop_atTop.eventually (Gauge.account W φ m' B)] with n hn hN hX
  intro a hu
  have hd := hn a hu
  refine ⟨hd,?_⟩
  unfold Fields
  intro hj hs K hK hkw
  have hh (z) (hz : z ∈ K) : z ∈ MovingCap.admissible a ∧ z ∈ MovingCap.physical a A x₀ ∧
      z ∈ MovingCap.viable a C θ E d := by
    obtain ⟨L,c,Q,M,D,h,rfl,hcap⟩ := hkw z hz
    obtain ⟨p,hi,hp⟩ := hd L c Q M D (h.full hx)
    exact ⟨hi,(h.data _ p hcap).2.1,(hp (hcap.strict hA)).1⟩
  have hi : K ⊆ MovingCap.admissible a := fun z hz => (hh z hz).1
  have hp : K ⊆ MovingCap.physical a A x₀ := fun z hz => (hh z hz).2.1
  have hvi : K ⊆ MovingCap.viable a C θ E d := fun z hz => (hh z hz).2.2
  obtain ⟨_,_,he⟩ := (hN a).2 A hA x₀ hx K hK hi
  rw [Set.inter_eq_self_of_subset_left hp] at he
  have hna := a.pos
  exact ⟨he,fun f => (MovingCap.monitor_continuous hj hs (hX a)
    (σ:=((n:ℝ)^d)⁻¹) (by positivity) f).mono hi,
    fun D hD => motion_of_field hj hs (MovingCap.field_on (hX a) hpos hK hi hvi D hD _ _)⟩


end FrozenMatrix
end Critical.Shield.Prescribed
