import PaperAlignment.CommonPhiLift
import PaperAlignment.CommonPhiPhase

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open Method.Vary Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
local notation "Column" => Velocity MatrixData
variable {n θ C g d : ℝ} {T : Readings MatrixData}
local notation "r" => Tangent.Radii.radius n n θ
local notation "J" => Tangent.Radii.count n n θ
open private final_decay from PaperAlignment.CommonPrescribedShot

/-- Only the trajectory selected by the two matched columns is needed. -/
def Selected (T : Readings MatrixData) (C d n g : ℝ) (X : Column) : Prop :=
  ∃ (a b : ℝ) (ρ : Tangent.Data MatrixData), Matched (T.m 0) (T.b 0) C d n g a b ∧
    X = Tangent.Match.trial a b g (1,ρ)

theorem Chain.selected (h : Chain T C d n θ g) : ∃ X, Selected T C d n g X ∧ Ends T C d n θ g X := by
  have hn := h.regime.ready.large
  have hc := h.regime.ready.constant
  obtain ⟨a,b,hf,_⟩ := h.estimates.solve (zero_le_one.trans hn) h.pos h.small
  let z := Shooting.resolved h.regime h.schedule h.pos h.coupling h.estimates.lead
    hf (h.start a b hf) (h.loop a b hf)
  obtain ⟨ρ,⟨he,_,_,_,hv,hG,_,hd⟩,_⟩ := z.T_decay
  let X : Column := Tangent.Match.trial a b g (1,ρ)
  have heq : velocity n θ X = z.forward ρ := by
    change ((1*a+ρ.1) / r 0 ^ 2,1*b+g*ρ.2.1,ρ.2.2) =
      (a / r 0 ^ 2 + ρ.1 / r 0 ^ 2,b+g*ρ.2.1,ρ.2.2)
    rw [one_mul,one_mul,add_div]
  refine ⟨X,⟨a,b,ρ,hf,rfl⟩,rfl,he,?_,?_,?_,hd,?_⟩
  · rw [heq]
    exact Shooting.resolved_scalar h.regime h.schedule h.pos h.coupling h.estimates.lead
      hf (h.start a b hf) (h.loop a b hf) ρ he
  · rw [heq]; exact hv
  · rw [heq]; exact hG
  refine (hd J le_rfl).trans ?_
  change 4*(1+C)*(g*n^(-1/50:ℝ)) * (r 0/r J)^(1/4:ℝ) ≤ _
  rw [mul_assoc]
  have hu := (h.regime.weak h.pos h.coupling).trans
    (Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num))
  exact mul_le_mul_of_nonneg_left (final_decay h.schedule hu) (by positivity)

#print axioms Chain.selected
end Critical.Shield.Prescribed

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiSweepFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open scoped ScoreNoise ContinuousMap
open Tangent.Cylindrical
set_option synthInstance.maxHeartbeats 150000
local instance commonPhiSweepRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonPhiSweepRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]

structure AnchorSite.Terminal {i : Cutoff} (p : AnchorSite a i x Gₐ)
    (v : State) {ρ : ℝ} (hρ : 0 < ρ) (D : ℝ) where
  Γ : Type
  I : Type
  [meas : MeasurableSpace Γ]
  ν : ProbabilityMeasure Γ
  d : Channel.Stencil Γ I (terminalFace a+1) n
  b : Raw.Readings ((p.interior.phiPlane p.lower p.upper p.matrix).channels (terminalFace a)) Γ I n
  residual : p.interior.RawTerminal p.lower p.upper p.matrix p.index p.arc (ν : Measure Γ)
    d b v hρ D

attribute [local instance] AnchorSite.Terminal.meas

theorem phi_raw_window (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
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
          ∀ {ρ : ℝ} (hρ : 0 < ρ), ρ < 1/32 →
          ∀ {T : Readings MatrixData},
          PhiRows T C (coefficient Gₐ) n θ i.length (coupling i.strength i.ε) →
          (p.interior.phiPlane p.lower p.upper p.matrix).Exclusion (terminalFace a) (expense m (sourceExponent m)) →
          (∀ X, Selected T C (coefficient Gₐ) n (coupling i.strength i.ε) X →
            Ends T C (coefficient Gₐ) n θ (coupling i.strength i.ε) X →
            Nonempty (p.Terminal
              (velocity n θ X) hρ (T.D (Tangent.Radii.count n n θ) X))) →
          p.PhiDirection C θ E d := by
  obtain ⟨Cₘ,hₘ,hp⟩ := anchor_window (m:=m) W φ hβ
  refine ⟨Cₘ,hₘ,?_⟩
  intro F hF δ hδ
  filter_upwards [phiSupplyTest (W:=W) (φ:=φ) (m:=m)
    (by linarith only [hC] : 0 ≤ C) hE (sourceExponent m) d] with B hb
  filter_upwards [hp F hF δ hδ,tendsto_natCast_atTop_atTop.eventually hb,
    tendsto_natCast_atTop_atTop.eventually
      (phi_chain (W:=W) (φ:=φ) (m:=m) (B:=B) hC hθ hs),
    tendsto_natCast_atTop_atTop.eventually (Interior.raw_trial W φ m B)] with n hm ht hr he'
  intro a i hi Gₐ hₐ hx G' hg hG hnear c
  obtain ⟨he,h⟩ := hm a i hi Gₐ hₐ hx G' hg hG hnear c
  refine ⟨he,?_⟩
  intro R hR hd
  obtain ⟨hm,p,hi',hc,hg'⟩ := h R hR hd
  refine ⟨hm,p,hi',hc,hg',?_⟩
  intro ρ hρ hu T t hf hh
  have ch := hr p hi.2 hₐ t
  obtain ⟨X,hx,hX⟩ := ch.selected
  obtain ⟨e⟩ := hh X hx hX
  have tr := he' p.interior p.lower p.upper p.matrix p.index p.arc p.length
    (div_nonneg a.pos.le (by norm_num)) (e.ν : Measure e.Γ) e.d e.b (velocity n θ X) hρ e.residual
  have hf' := ht p hρ hu ch hf X hX tr
  exact ⟨velocity n θ X,hX.scalar,hX.noise,hX.matrix,hf'⟩

#print axioms phi_raw_window
end Critical.Shield.Prescribed
