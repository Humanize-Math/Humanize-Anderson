import PaperAlignment.CommonPhiRate
import PaperAlignment.CommonPhiNeighborhood
import Critical.PivotForward

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiTangentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Exposure
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} {hₐ : matrixCube Gₐ (1/8)}
  (p : Exposure Z hₐ s δ) (z : Z)
open VaryMatrix

theorem insertion_shift (x v : State) (θ : ℝ) :
    p.insertion z (x+θ • v) = p.insertion z x + (θ:ℂ) • p.insertion z v := by
  ext f : 1
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    insertion_apply,insertion_apply,insertion_apply]
  exact kinetic_shift x v θ (p.liftR z f)

theorem motion_shift (x v : State) (θ : ℝ) (D E : UnitTorusOperator) :
    p.motion z (x+θ • v) (D+θ • E) = p.motion z x D + θ • p.motion z v E := by
  simp only [motion,insertion_shift,Complex.coe_smul,add_mul,smul_mul_assoc,
    add_add_add_comm (p.insertion z x),mul_add,mul_smul_comm,smul_add,smul_neg,neg_add]

theorem strong_insertion (hv : StronglyMeasurable p.bare.V) (v : State) :
    StronglyMeasurable (fun z => p.insertion z v) := by
  have hh : StronglyMeasurable p.graph :=
    stronglyMeasurable_const.add ((hv.add stronglyMeasurable_const).mul stronglyMeasurable_const)
  have he : Continuous (fun x : Set.range p.graph => Ring.inverse x.val) := by
    refine (continuousOn_iff_continuous_restrict (f:=Ring.inverse) (s:=Set.range p.graph)).mp ?_
    rintro _ ⟨z,rfl⟩
    obtain ⟨b,hb⟩ := (p.graph_rule z).1
    rw [←hb]
    exact (hasFDerivAt_ringInverse (𝕜 := ℝ) b).continuousAt.continuousWithinAt
  have hg : StronglyMeasurable (rangeFactorization p.graph) :=
    (Embedding.comp_stronglyMeasurable_iff Topology.IsEmbedding.subtypeVal).mp hh
  exact stronglyMeasurable_const.mul (he.comp_stronglyMeasurable hg)

theorem integrable_motion {μ : Measure Z} [IsFiniteMeasure μ] {V : ℝ}
    (hv : StronglyMeasurable p.bare.V) (hb : ∀ z, ‖p.bare.V z‖ ≤ V)
    (v : State) {D : Z → UnitTorusOperator} (hd : Integrable D μ) :
    Integrable (fun z => p.motion z v (D z)) μ := by
  let c := time s / δ
  have hr := (p.strong hv).aestronglyMeasurable (μ:=μ)
  have hi : Integrable (fun z => p.insertion z v) μ := by
    refine (integrable_const (8*‖kinetic v‖ * (1+(1+time s*V)/δ))).mono'
      (p.strong_insertion hv v).aestronglyMeasurable (.of_forall fun z => ?_)
    have ht := time_pos s
    have hδ := p.pos
    refine (p.insertion_bound z v).trans ?_
    gcongr
    exact hb _
  have hR : ∀ᵐ z ∂μ, ‖p.resolved z‖ ≤ c := .of_forall p.bound
  have hu : Integrable (fun z => D z * p.resolved z) μ :=
    (hd.norm.mul_const c).mono' (hd.aestronglyMeasurable.mul hr)
      (hR.mono fun z hz => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
  have hh := hi.add hu
  refine ((hh.norm.const_mul c).mono' (hr.mul hh.aestronglyMeasurable)
    (hR.mono fun z hz => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hz (norm_nonneg _)))).neg

end Exposure

namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j)
local notation "δ₀" => 10*q.setup.δ

def exposure := (h.allowed.phiView hₐ hj hs).onSource W

def tangentMap (z : ℕ → Ω) : Input →ₗ[ℝ] UnitTorusOperator where
  toFun v := (h.exposure hj hs).motion z v.2.1 (h.tangentJet j z v)
  map_add' u v := by
    have hh := (h.exposure hj hs).motion_shift z u.2.1 v.2.1 1
      (h.tangentJet j z u) (h.tangentJet j z v)
    simp only [one_smul] at hh
    rw [map_add]
    exact hh
  map_smul' t v := by
    let D := h.tangentJet j z v
    have hh := (h.exposure hj hs).motion_shift z (0:State) v.2.1 t 0 D
    have hz := (h.exposure hj hs).motion_shift z (0:State) 0 1 0 0
    simp only [one_smul,add_zero] at hz
    have h₀ := add_left_cancel ((add_zero ((h.exposure hj hs).motion z 0 0)).trans hz)
    rw [zero_add,zero_add,← h₀,zero_add] at hh
    rw [map_smul]
    exact hh

theorem integrable_tangent {X : ℝ} (p : a.Account X) (hw : ∀ᶠ u in 𝓝 w, PhiPlane a hₐ u) (v : Input) :
    IntegrableOn (fun z => h.tangentMap hj hs z v) (h.safeSet j) (P₀) :=
  (h.exposure hj hs).integrable_motion
    ((h.allowed.phiStrongPre hₐ j).comp_measurable (restore_measurable W))
    (fun z => h.allowed.phiBounded hₐ hj (restore W z)) v.2.1 (h.tangentJet_integrable hj hw p v)

end PhiPlane
end Critical.Shield.Prescribed
