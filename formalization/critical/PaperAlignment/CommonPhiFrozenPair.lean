import PaperAlignment.CommonPhiFrozenWindow

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiFrozenPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def TrialBounds (a : Gauge W φ m B N) (hβ : β ≤ 1/100)
    (θ C J A Cₘ x₀ : ℝ) (b : ℕ) {α : ℝ} (ha : 0 < α) (l : Direct.List)
    (Z : ℕ → ℕ → ℝ) (U : ℕ → ℕ → Finset ℕ) : Prop :=
  ∀ (L c Q : ℝ) (M D : KineticMatrix) (h : FullWindow N Cₘ x₀ L c Q M D),
    let hL := a.pos.trans_le h.length.1
    StrictCap a A hL h.positive c M D →
    JointEstimates a hβ θ C J b ha l Z U (cutoff hL h.positive) c D M

def Directions (a : Gauge W φ m B N) (hβ : β ≤ 1/100)
    (θ C E A Cₘ x₀ : ℝ) (d : ℕ) : Prop :=
  ∀ (L c Q : ℝ) (M D : KineticMatrix) (h : FullWindow N Cₘ x₀ L c Q M D),
    let hL := a.pos.trans_le h.length.1
    let i := cutoff hL h.positive
    AnchorSite a i (center i c M) D ∧
    chart L c Q M D ∈ MovingCap.admissible a ∧
    (StrictCap a A hL h.positive c M D →
      chart L c Q M D ∈ MovingCap.viable a C θ E d ∧
      PointTest (terminal_spec a hβ).1 (terminal_spec a hβ).2 θ C E d L c Q M D)

theorem frozen_pair (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hβ : β ≤ 1/100)
    {θ E J α : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1/5000) (hE : 0 ≤ E) (d : ℕ) (A : ℝ) (hx : x₀ ≤ 1/4) {Cₘ : ℝ} (hₘ : 0 < Cₘ)
    (hB : 0 ≤ m.width.B) (d₀ : Direct.List) (hJ : 1 ≤ J)
    (hδ : J*(8*(10*q.setup.δ)*(2*m.H+1)) < 1)
    (ha : 0 < α) (l : Direct.List) (Z : ℕ → ℕ → ℝ)
    (U : ℕ → ℕ → Finset ℕ) (hU : ∀ i j u, u ∈ U i j → j ≤ u)
    (hne : ∀ i j, (U i j).Nonempty)
    (small : ∀ i, Tendsto (Z i) atTop (𝓝 0)) :
    ∀ᶠ C : ℝ in atTop,
    ∀ᶠ b : ℕ in atTop, let m := Selection.method hB d₀ b m
    ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m B n),
    TrialBounds a hβ θ C J A Cₘ x₀ b ha l Z U → Directions a hβ θ C E A Cₘ x₀ d := by
  filter_upwards [phi_joint_direction W φ m hβ hθ hs hE d hₘ hB d₀ hJ hδ ha l Z U hU hne small]
    with C hC
  filter_upwards [hC] with b hb
  filter_upwards [hb] with B hB'
  filter_upwards [hB'] with n hn
  intro a ht L c Q M D h hL i
  have he : |i.y*Real.sqrt D.det/i.length-1| ≤ 1/4 := by
    unfold i
    rw [clock_eq,clock_offset]
    exact h.clock.trans hx
  obtain ⟨p,_,_,_,hd⟩ := hn a i (by unfold i; rw [length_eq]; exact h.length) D h.pair.reference
    h.pair.symmetric he M h.pair.symm h.pair.near c
    (by unfold i; rw [mass_unit]; exact h.mass)
  have he' := (p.coordinates_physical h.pair.reference h.pair.symmetric rfl 1 1).1
  refine ⟨p,?_,?_⟩
  · rw [←chart_eq hL h.positive]; exact he'
  intro hcap
  have hv := hd (ht L c Q M D h hcap)
  exact ⟨⟨i,center i c M,D,p,h.pair.symmetric,he,(chart_eq hL h.positive c M D).symm,hv⟩,
    point_of_direction hL h.positive p h.pair.reference h.pair.symmetric hv⟩

end FrozenMatrix
end Critical.Shield.Prescribed
