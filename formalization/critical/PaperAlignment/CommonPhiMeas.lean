import PaperAlignment.CommonPhiPhase

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiMeasFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent Tangent.Cylindrical Channel
open scoped ScoreNoise ContinuousMap
local instance commonPhiMeasRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonPhiMeasRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
set_option synthInstance.maxHeartbeats 150000

namespace Interior
variable (h : Interior a L x) (hl : 1 < L) (hu : L < n+2)
  (hₐ : matrixCube Gₐ (1/8)) {j : ℕ} (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j)
  (v : State)

theorem phiSourceDerivativeMeasured :
    let r := h.phiPlane hl hu hₐ
    let V := r.jet j (direction x v) a.surface ∘ restore W
    let p := (h.allowed.phiView hₐ hj hs).onSource W
    AEStronglyMeasurable (fun z => p.motion z v (V z)) ((P₀).restrict (restore W ⁻¹' r.safe j)) := by
  intro r V p
  let F t := (h.phiPath hₐ hj hs v t).onSource W
  let u (k : ℕ) := 1/((k:ℝ)+1)
  have he : F 0 = p := by unfold F p; rw [h.phiPathZero]
  have ht : Tendsto u atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun k => (by change 1/((k:ℝ)+1) ≠ 0; positivity)⟩
  have hh (t) : StronglyMeasurable (F t).resolved := by
    unfold F phiPath
    split <;> exact Exposure.strong _ ((Allowed.phiStrongPre _ _ _).comp_measurable (restore_measurable W))
  have hk : ∀ᶠ t in 𝓝 (0:ℝ), ∃ g : matrixCube (G (x+t • v)) (1/8),
      (F t).bare.ref.D = (matrixKinetic (G (x+t • v)) g).D := h.phiPathSymbol hₐ hj hs v
  rw [← he]
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun k =>
    (((hh (u k)).sub (hh 0)).const_smul (u k)⁻¹).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_of_ae (h.phiRestoredDifferential v hl hu hₐ hj hs a.surface_coupled ht),
    ae_restrict_mem ((r.safe_meas hj).preimage (restore_measurable W))] with z hz hg
  exact (Exposure.resolvent_sequence F hk ht (z:=z) (D:=V z) (hz (r.safe_good hg))).vel

variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] (ν : Measure Γ)
  (d : Channel.Stencil Γ I (j+1) n)
  (b : Raw.Readings ((h.phiPlane hl hu hₐ).channels j) Γ I n)

/-- Derivative of the inverse with both parameter and Gaussian variations. -/
def movedInverse (z : ℕ → Ω) :=
  let r := h.phiPlane hl hu hₐ
  let p := (h.allowed.phiView hₐ hj hs).onSource W
  let V := r.jet j (direction x v) a.surface ∘ restore W
  let J := Region.compressed p.resolved (r.sheet hj).rate
  p.motion z v (V z) + J z ((b.motion W d).average ν z)

theorem moved_measured [IsProbabilityMeasure ν] (hn : 1 ≤ n) :
    AEStronglyMeasurable (h.movedInverse hl hu hₐ hj hs v ν d b)
      ((P₀).restrict (restore W ⁻¹' (h.phiPlane hl hu hₐ).safe j)) := by
  let r := h.phiPlane hl hu hₐ
  let p := (h.allowed.phiView hₐ hj hs).onSource W
  have hv : p.bare.V = r.phase j ∘ restore W := by
    funext z
    unfold PhiPlane.phase PhiPlane.stage
    rw [r.toPosition.phiIdentify h.allowed (neg_neg _) rfl hₐ]
    rfl
  have hr : StronglyMeasurable p.resolved :=
    p.strong ((h.allowed.phiStrongPre hₐ j).comp_measurable (restore_measurable W))
  obtain ⟨⟨c⟩,_⟩ := r.spin_charts (ν:=ν) d b p hj hn hv hr
  have hb : AEStronglyMeasurable ((b.motion W d).average ν) (P₀) :=
    ((b.measured_raw W d).aestronglyMeasurable (μ:=(P₀).prod ν)).integral_prod_right'
  have hi := c.measured
  have ht := (show Continuous (fun x : (Directions (j+1) →L[ℝ] Operator) × Directions (j+1) =>
    x.1 x.2) by fun_prop).comp_aestronglyMeasurable (hi.prodMk hb)
  exact (h.phiSourceDerivativeMeasured hl hu hₐ hj hs v).add ht.restrict

#print axioms moved_measured
end Interior
end Critical.Shield.Prescribed
