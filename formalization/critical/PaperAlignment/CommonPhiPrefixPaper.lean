import PaperAlignment.CommonPhiPrefixWindow
import PaperAlignment.CommonPhiContactPaper

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiPrefixPaperFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {A Cₘ x₀ : ℝ} [StandardBorelSpace Ω] [Nonempty Ω]

/-- A nonzero bare response localizes the mass and enforces the strict
inner cap on a fixed multiple of the cutoff scale. Any later first hit
must occur beyond this scale and beyond the first mesh interval. -/
theorem prefix_paper (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hβ : β ≤ 1/100)
    (hH : 4 ≤ m.H) (hδ : 6*(10*q.setup.δ) ≤ 1/4) (hx : x₀ ≤ 1/4) :
    ∀ᶠ Cₘ : ℝ in atTop, ∃ r₁ > 0, ∀ᶠ A : ℝ in atTop, ∀ᶠ B : ℝ in atTop,
    ∀ F : C(UnitTorus, ℝ),
      ContDiff ℝ 16 (fun x : Coordinates 4 => F (torusProjection4 1 x)) →
    ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
    ∀ b : Bank, let m := {m with probes := b.tests}
    ∀ a : Gauge W φ m B n,
    ∀ L ∈ Set.Icc (n:ℝ) (n+1:ℝ), ∀ Q : ℝ, ∀ hQ : 0 < Q,
    ∀ M D, Working.Pair n M D → |Working.offset L Q D| ≤ x₀ →
    ∃ hG : matrixCube M (1/8), ∀ c : ℝ,
      (∃ R : Ω → UnitTorusOperator, ∀ᵐ z ∂(P : Measure Ω),
        IsDomainInverse (bare W φ L c Q M hG z) (R z)) ∧
      ∀ R : Ω → UnitTorusOperator,
        (∀ᵐ z ∂(P : Measure Ω), IsDomainInverse (bare W φ L c Q M hG z) (R z)) →
        δ ≤ 1 - Trajectory.FirstContact.M P (realEntry R (Outer.testVector F)) →
        |c-1| < Cₘ*Q*Real.exp (2*L)/2 ∧
        ∃ h : FullWindow n Cₘ x₀ L c Q M D,
        let i := cutoff (a.pos.trans_le h.length.1) hQ
        ∃ p : AnchorSite a i (center i c M) D,
        let r := p.interior.phiPlane p.lower p.upper p.matrix
        (∀ (j : ℕ) (hj : j ≤ a.grid.k), a.grid.t j ≤ max (2*a.startTime) (r₁*i.ε^2) →
          ∀ v : a.grid.arc j, |r.capValue hj v| < A*Q/100) ∧
        ((∀ (j : ℕ) (hj : j ≤ a.grid.k) (u : a.grid.arc j),
          u.val ≤ -((n:ℝ)/100) → |r.capValue hj u| < A*Q/100) ∨
          ∃ (j : ℕ) (hj : j < a.grid.k) (u : a.grid.arc (j+1)),
          max (2*a.startTime) (r₁*i.ε^2) < a.grid.t (j+1) ∧ r.FirstCross (A*Q/100) j hj u) := by

  filter_upwards [contact_paper W φ m hβ hH hδ hx,eventually_gt_atTop (0:ℝ)] with Cₘ hm hC
  obtain ⟨r₁,hr₁,hr⟩ := prefix_window W φ m hβ hH hδ hC hx
  refine ⟨r₁,hr₁,?_⟩
  filter_upwards [hm,hr] with A hA hA'
  filter_upwards [hA',eventually_ge_atTop (1:ℝ)] with B hB hB'
  intro F hf δ hδ'
  filter_upwards [hA F hf δ hδ',hB] with n hn hcost
  intro b m' a L hL Q hQ M D hpair hc
  obtain ⟨hG,hm'⟩ := hn B hB' b a L hL Q hQ M D hpair hc
  refine ⟨hG,fun c => ⟨(hm' c).1,?_⟩⟩
  intro R hR hnonzero
  obtain ⟨hhalf,h,p,hp,hcross⟩ := (hm' c).2 R hR hnonzero
  obtain ⟨_,hprefix⟩ := hcost b a L c Q M D h
  refine ⟨hhalf,h,p,?_,?_⟩
  · intro j hj ht
    rcases le_max_iff.mp ht with ht|ht
    · exact hp j hj ht
    exact hprefix j hj ht
  rcases hcross with hall|⟨j,hj,u,hu,hc'⟩
  · exact Or.inl hall
  exact Or.inr ⟨j,hj,u,max_lt hu (lt_of_not_ge (fun ht =>
    not_le_of_gt (hprefix _ hj ht u) hc'.hit)),hc'⟩

#print axioms prefix_paper
end FrozenMatrix
end Critical.Shield.Prescribed
