import PaperAlignment.CommonPhiDetector
import PaperAlignment.CommonPhiCalibrated
import Critical.StripEntry

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiMeasuredFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Alarm Method
open scoped ScoreNoise ContinuousMap ENNReal
open Tangent.Cylindrical
set_option synthInstance.maxHeartbeats 150000
local instance commonPhiMeasuredRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonPhiMeasuredRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- The measured table is built on the actual product law and on the
given physical evolution at fixed reference matrix. The only free cost
is the point envelope, tested against the physical terminal kernel. -/
theorem phi_measured_window (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hβ : β ≤ 1/100)
    {θ E J α : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1/5000) (hE : 0 ≤ E) (d : ℕ)
    (hB : 0 ≤ m.width.B) (d₀ : Direct.List) (hJ : 1 ≤ J)
    (hδ : J*(8*(10*q.setup.δ)*(2*m.H+1)) < 1)
    (ha : 0 < α) (l : Direct.List) (Z : ℕ → ℕ → ℝ)
    (small : ∀ i, Tendsto (Z i) atTop (𝓝 0)) :
    ∀ᶠ C : ℝ in atTop, 
    ∀ᶠ b : ℕ in atTop, let m := Selection.method hB d₀ b m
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
          ∃ (fit : Tangent.Radii.Fit (n:ℝ) n θ) (hy : a.Account (Real.exp (2*(n:ℝ)))),
          ∀ point : ℕ → Tangent.Match.Velocity MatrixData → ℝ, ∀ hp : ∀ j X, 0 ≤ point j X,
          let t := p.physicalTable fit hβ hy point hp
          let T := t.physicalReadings
          ∀ {ρ : ℝ} (hρ : 0 < ρ), ∀ hr : ρ < 1/32,
          t.Expansions φ Gₐ C i.length c (coupling i.strength i.ε) →
          (p.interior.phiPlane p.lower p.upper p.matrix).EarlierBudget (terminalFace a)
            (expense m (sourceExponent m)) J b ha l Z →
          (∀ X, Selected T C (coefficient Gₐ) n (coupling i.strength i.ε) X →
            Ends T C (coefficient Gₐ) n θ (coupling i.strength i.ε) X →
            Nonempty (p.KernelTrial
              (velocity n θ X) hρ hr (T.D (Tangent.Radii.count n n θ) X))) →
          p.PhiDirection C θ E d := by
  filter_upwards [broad_window φ,eventually_ge_atTop (2:ℝ)] with C hW hC
  filter_upwards [phi_detector_window W φ m hβ hC hθ hs hE d hB d₀ hJ hδ ha l Z small]
    with b hb
  let m' := Selection.method hB d₀ b m
  obtain ⟨Cₘ,hₘ,hp⟩ := hb
  refine ⟨Cₘ,hₘ,?_⟩
  intro F hF δ hd
  filter_upwards [hp F hF δ hd] with B hB'
  filter_upwards [hB',tendsto_natCast_atTop_atTop.eventually (Gauge.account W φ m' B),
    tendsto_natCast_atTop_atTop.eventually (hW Cₘ),
    tendsto_natCast_atTop_atTop.eventually (Tangent.Radii.fits hθ (by linarith only [hs]))]
    with n hn hA hw hf
  intro a i hi Gₐ hₐ hx G' hg hG hnear c
  obtain ⟨he,h⟩ := hn a i hi Gₐ hₐ hx G' hg hG hnear c
  refine ⟨he,?_⟩
  intro R hR hd
  obtain ⟨hm,p,hi',hc,hg',ht⟩ := h R hR hd
  have fit : Tangent.Radii.Fit (n:ℝ) n θ := hf le_rfl (by linarith only [a.pos])
  refine ⟨hm,p,hi',hc,hg',fit,hA a,?_⟩
  intro point hpoint t T ρ hρ hu hex hf hh
  have hmass : |c-1| ≤ 2*Cₘ*(coupling i.strength i.ε)^2/(Real.exp (-i.length))^2 := by
    rw [entry_scale,div_eq_mul_inv,← inv_pow]
    nlinarith only [hm,abs_nonneg (c-1)]
  have hs' := hex.calibrated hw (by linarith only [hC]) hi.1 hi.2
    p.interior.coupling p.coupling_bound hmass p.matrix
  exact ht hρ hu hs' hf hh

#print axioms phi_measured_window
end Critical.Shield.Prescribed
