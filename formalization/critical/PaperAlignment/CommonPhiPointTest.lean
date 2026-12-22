import PaperAlignment.CommonPhiSweep
import PaperAlignment.CommonPhiPoints
import PaperAlignment.CommonPhiMeas

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiPointTestFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance commonPhiPointTestRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonPhiPointTestRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]


def AnchorSite.kernelNorm {i : Cutoff} (p : AnchorSite a i x Gₐ)
    (v : State) {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ < 1/32)
    {Γ I : Type} [MeasurableSpace Γ] (ν : ProbabilityMeasure Γ)
    (d : Channel.Stencil Γ I (terminalFace a+1) n)
    (b : Raw.Readings ((p.interior.phiPlane p.lower p.upper p.matrix).channels (terminalFace a)) Γ I n)
    (k : ℕ) : ℝ≥0∞ :=
  let r := p.interior.phiPlane p.lower p.upper p.matrix
  let T := p.interior.movedInverse p.lower p.upper p.matrix p.index p.arc v (ν : Measure Γ) d b
  ⨆ y, eLpNorm (fun z => PointKernel.entry p.matrix (n/100) hρ hr (T z) y) k
    ((Seed.product P : Measure (ℕ → Ω)).restrict (restore W ⁻¹' r.safe (terminalFace a)))

structure AnchorSite.KernelTrial {i : Cutoff} (p : AnchorSite a i x Gₐ)
    (v : State) {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ < 1/32) (D : ℝ) where
  Γ : Type
  I : Type
  [meas : MeasurableSpace Γ]
  ν : ProbabilityMeasure Γ
  d : Channel.Stencil Γ I (terminalFace a+1) n
  b : Raw.Readings ((p.interior.phiPlane p.lower p.upper p.matrix).channels (terminalFace a)) Γ I n
  k : ℕ
  order : 2 ≤ k
  nonneg : 0 ≤ D
  point : p.kernelNorm v hρ hr ν d b k ≤ ENNReal.ofReal D

attribute [local instance] AnchorSite.KernelTrial.meas

theorem AnchorSite.KernelTrial.terminal {i : Cutoff} {p : AnchorSite a i x Gₐ}
    {ρ D : ℝ} {hρ : 0 < ρ} {hr : ρ < 1/32} (c : p.KernelTrial v hρ hr D) (hn : 1 ≤ n) :
    Nonempty (p.Terminal v hρ D) := by
  let r := p.interior.phiPlane p.lower p.upper p.matrix
  have hm := p.interior.moved_measured p.lower p.upper p.matrix p.index p.arc v
    (c.ν : Measure c.Γ) c.d c.b hn
  refine ⟨⟨c.Γ,c.I,c.ν,c.d,c.b,?_⟩⟩
  apply PointKernel.point_bound p.matrix (n/100) hρ hr
    ((r.safe_meas p.index).preimage (restore_measurable W)) hm c.nonneg c.order
  have hx := c.point
  unfold kernelNorm at hx
  dsimp only at hx
  exact .of_forall (iSup_le_iff.mp hx)

theorem phi_kernel_window (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hβ : β ≤ 1/100)
    {C θ E : ℝ} (hC : 2 ≤ C) (hθ : 0 < θ) (hs : θ ≤ 1/5000) (hE : 0 ≤ E) (d : ℕ) :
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
          ∀ {ρ : ℝ} (hρ : 0 < ρ), ∀ hr : ρ < 1/32,
          ∀ {T : Readings MatrixData},
          PhiRows T C (coefficient Gₐ) n θ i.length (coupling i.strength i.ε) →
          (p.interior.phiPlane p.lower p.upper p.matrix).Exclusion (terminalFace a) (expense m (sourceExponent m)) →
          (∀ X, Selected T C (coefficient Gₐ) n (coupling i.strength i.ε) X →
            Ends T C (coefficient Gₐ) n θ (coupling i.strength i.ε) X →
            Nonempty (p.KernelTrial
              (velocity n θ X) hρ hr (T.D (Tangent.Radii.count n n θ) X))) →
          p.PhiDirection C θ E d := by
  obtain ⟨Cₘ,hₘ,hp⟩ := phi_raw_window W φ m hβ hC hθ hs hE d
  refine ⟨Cₘ,hₘ,?_⟩
  intro F hF δ hδ
  filter_upwards [hp F hF δ hδ] with B hb
  filter_upwards [hb,eventually_ge_atTop (1:ℕ)] with n hn hn'
  intro a i hi Gₐ hₐ hx G' hg hG hnear c
  obtain ⟨he,h⟩ := hn a i hi Gₐ hₐ hx G' hg hG hnear c
  refine ⟨he,?_⟩
  intro R hR hd
  obtain ⟨hm,p,hi',hc,hg',ht⟩ := h R hR hd
  refine ⟨hm,p,hi',hc,hg',?_⟩
  intro ρ hρ hu T t hf hh
  apply ht hρ hu t hf
  intro X hx hX
  obtain ⟨b⟩ := hh X hx hX
  exact b.terminal (by exact_mod_cast hn')

#print axioms phi_kernel_window
end Critical.Shield.Prescribed
