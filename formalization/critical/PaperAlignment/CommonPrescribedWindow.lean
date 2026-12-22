import PaperAlignment.CommonPrescribedCoordinate
import PaperAlignment.AnchorMass

/-! All symmetric bare matrices in the original window are usable.
The mass and the open strip are obtained from the outer detector. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPrescribedWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 800000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}
local notation "μ" => Method.supply P
open Alarm Method

theorem anchor_window (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hβ : β ≤ 1/100) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : C(UnitTorus, ℝ),
      ContDiff ℝ 16 (fun y : Coordinates 4 => F (torusProjection4 1 y)) →
      ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ {B : ℝ} (a : Gauge W φ m B n),
      ∀ i : Cutoff, i.length ∈ Set.Icc (n:ℝ) (n+1:ℝ) →
      ∀ Gₐ : KineticMatrix, matrixCube Gₐ (1/128) →
      |i.y*Real.sqrt Gₐ.det/i.length - 1| ≤ 1/4 →
      ∀ M' : KineticMatrix, (∀ a b, M' a b = M' b a) →
      ∀ (hG : matrixCube M' (1/8)), (∀ l k, |M' l k - Gₐ l k| ≤ ((n:ℝ)^4)⁻¹) →
      ∀ c : ℝ,
      (∃ R : Ω → UnitTorusOperator, ∀ᵐ z ∂(P : Measure Ω),
        IsDomainInverse (matrixHamiltonian W φ i c M' hG z) (R z)) ∧
      ∀ R : Ω → UnitTorusOperator,
      (∀ᵐ z ∂(P : Measure Ω), IsDomainInverse (matrixHamiltonian W φ i c M' hG z) (R z)) →
      δ ≤ 1 - M P (realEntry R (Outer.testVector F)) →
        |c-1| < C*(coupling i.strength i.ε)^2*(i.ε⁻¹)^2/2 ∧
        ∃ p : AnchorSite a i (center i c M') Gₐ,
          let r := p.interior.allowed.data
          r.i = i ∧ r.c = c ∧ r.G = M' := by
  obtain ⟨C,hC,h⟩ := Method.T_anchor_mass W φ
  refine ⟨C,hC,?_⟩
  intro F hs δ hδ
  filter_upwards [h F hs δ hδ,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (C*(2*Real.pi)^2))] with n hn hn'
  intro B a i hi Gₐ hₐ hx M' hsym hG hnear c
  obtain ⟨he,hf⟩ := hn i hi Gₐ hₐ hx M' hsym hG c
  refine ⟨he,?_⟩
  intro R hR hd
  obtain ⟨hm,_⟩ := hf R hR hd
  have p := site_of_near (x:=center i c M') hC.le hβ a hi.1
    (by simpa only [Nat.floor_natCast] using hi.2) hn' hₐ
    (by rw [center_matrix hsym];exact hnear) hx rfl hm
  exact ⟨hm,p,center_data p hsym⟩

#print axioms anchor_window
end Critical.Shield.Prescribed
