import PaperAlignment.CommonPhiShot
import PaperAlignment.CommonPhiTrial
import PaperAlignment.CommonPrescribedWindow

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "μ" => Method.supply P
local notation "Q₀" => normalProduct (Seed.product P)

open Tangent.Match Lifts
variable {Γ I U : Type} [MeasurableSpace Γ] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [CompleteSpace U] {ν : Measure Γ} [IsFiniteMeasure ν]
open Alarm Method

/-- At fixed reference, one physical direction works for every test of norm
at most E. The second coordinate of v is the velocity of the variance. -/
def AnchorSite.PhiDirection {i : Cutoff} (p : AnchorSite a i x Gₐ)
    (C θ E : ℝ) (d : ℕ) : Prop :=
  ∃ v : State,
    |v.1| * Tangent.Radii.radius n n θ 0 ^ 2 ≤ 2*n ∧
    |v.2.1 + coefficient Gₐ * (x.2.1^2)^2| ≤ Tangent.cost C*(x.2.1^2)^2*n^(-1/200:ℝ) ∧
    ‖v.2.2‖ ≤ 184*(1+C)*x.2.1^2*n^(-1/200:ℝ) ∧
    ∀ f : UnitTorusL2, ‖f‖ ≤ E →
      let b := p.interior.phiPath p.matrix p.index p.arc v
      Filter.limsup (fun t => dist ((b t).average Q₀ ((n^d)⁻¹) f)
        ((b 0).average Q₀ ((n^d)⁻¹) f) / |t|) (𝓝[≠] 0) ≤ 2 * Real.exp (-n/10)

/-- The mass assertion is independent of the three remaining conditions
on the tangent measurements, missed local tests and Gaussian transport. -/
theorem phi_anchor_window (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hβ : β ≤ 1/100)
    {C θ E : ℝ} (hC : 2 ≤ C) (hθ : 0 < θ) (hs : θ ≤ 1/5000) (hE : 0 ≤ E) (K : ℝ) (d : ℕ) :
    ∃ Cₘ : ℝ, 0 < Cₘ ∧ ∀ F : C(UnitTorus, ℝ),
      ContDiff ℝ 16 (fun y : Coordinates 4 => F (torusProjection4 1 y)) →
      ∀ δ > 0, ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m B n),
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
        |c-1| < Cₘ*(coupling i.strength i.ε)^2*(i.ε⁻¹)^2/2 ∧
        ∃ p : AnchorSite a i (center i c M') Gₐ,
          let r := p.interior.allowed.data
          r.i = i ∧ r.c = c ∧ r.G = M' ∧
          ∀ {ρ : ℝ} (hρ : 0 < ρ), ρ < 1/32 →
          ∀ {T : Readings MatrixData},
          PhiRows T C (coefficient Gₐ) n θ i.length (coupling i.strength i.ε) →
          (p.interior.phiPlane p.lower p.upper p.matrix).Exclusion (terminalFace a) (expense m K) →
          (∀ X, Ends T C (coefficient Gₐ) n θ (coupling i.strength i.ε) X →
            Nonempty (p.interior.PhiTransportTrial p.lower p.upper p.matrix p.index p.arc ν I U
              (velocity n θ X) hρ K (T.D (Tangent.Radii.count n n θ) X))) →
          p.PhiDirection C θ E d := by
  obtain ⟨Cₘ,hₘ,hp⟩ := anchor_window (m:=m) W φ hβ
  refine ⟨Cₘ,hₘ,?_⟩
  intro F hF δ hδ
  filter_upwards [phiAnchorTest (W:=W) (φ:=φ) (m:=m) (ν:=ν) (I:=I) (U:=U)
    (by linarith only [hC] : 0 ≤ C) hE K d] with B hb
  filter_upwards [hp F hF δ hδ,tendsto_natCast_atTop_atTop.eventually hb,
    tendsto_natCast_atTop_atTop.eventually
      (phi_chain (W:=W) (φ:=φ) (m:=m) (B:=B) hC hθ hs)] with n hm ht hr
  intro a i hi Gₐ hₐ hx G' hg hG hnear c
  obtain ⟨he,h⟩ := hm a i hi Gₐ hₐ hx G' hg hG hnear c
  refine ⟨he,?_⟩
  intro R hR hd
  obtain ⟨hm,p,hi',hc,hg'⟩ := h R hR hd
  refine ⟨hm,p,hi',hc,hg',?_⟩
  intro ρ hρ hu T t hf hh
  obtain ⟨X,hX,hf'⟩ := ht p hρ hu (hr p hi.2 hₐ t) hf hh
  exact ⟨velocity n θ X,hX.scalar,hX.noise,hX.matrix,hf'⟩

#print axioms phi_anchor_window
end Critical.Shield.Prescribed
