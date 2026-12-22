import PaperAlignment.CommonPhiRaw
import Critical.PivotParameter

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiStrictFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent VaryMatrix RollingNoise.Six
open scoped ContinuousMap
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j ≤ a.grid.k)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

/- The extension is used solely to take limits at interior parameters.
The value outside the parameter strip plays no role. -/
open Classical in
def extended (a : Gauge W φ m B n) (hₐ : matrixCube Gₐ (1/8))
    (j : ℕ) (u : Input) (z : ℕ → Ω) : UnitTorusOperator :=
  if g : PhiPlane a hₐ u then g.phase j (restore W z) else 0

def safeSet (j : ℕ) := restore W ⁻¹' h.safe j

theorem safeSet_meas (hj : j ≤ a.grid.k) : MeasurableSet (h.safeSet j) :=
  (h.safe_meas hj).preimage (restore_measurable W)

private theorem base_cont {b : ℕ → Input} {z : Space Ω} (hs : h.toPosition.Dry z)
    (g : ∀ i, PhiPlane a hₐ (b i)) (ht : Tendsto b atTop (𝓝 w))
    (hf : Tendsto (fun i => (g i).toPosition.raw z) atTop (𝓝 (h.toPosition.raw z))) :
    Tendsto (fun i => (g i).phase 0 z) atTop (𝓝 (h.phase 0 z)) := by
  let c := fun i => (g i).toPosition
  have hh : Tendsto (fun i => (b i).2.1.1) atTop (𝓝 w.2.1.1) := ht.snd_nhds.fst_nhds.fst_nhds
  change Tendsto (fun i => (c i).allowed.base.V z) atTop (𝓝 (h.toPosition.allowed.base.V z))
  rw [h.toPosition.dry_value hs]
  refine ((Gauge.multiplication.continuous.tendsto _).comp
    ((((hh.sub_const 1).smul (tendsto_const_nhds (x := (1:Gauge.Field)))).sub hf))).congr' ?_
  filter_upwards [h.toPosition.dry_near hs c ht hf] with i hi
  exact ((c i).dry_value hi).symm

def rate (j : ℕ) (v : Input) := h.jet j v a.surface ∘ restore W

include hj in
theorem strict (hw : ∀ᶠ u in 𝓝 w, PhiPlane a hₐ u) :
    StrictLimits ((P₀).restrict (h.safeSet j)) (extended a hₐ j) w (h.rate j) := by
  intro v b hb'
  have hb : Tendsto (fun n => (b n).1) atTop (𝓝 w) := offsets_base.comp hb'
  have hm : Tendsto (fun n => (b n).1+(b n).2 • v) atTop (𝓝 w) := (offsets_move v).comp hb'
  have ht : Tendsto (fun n => (b n).2) atTop (𝓝 0) :=
    (continuous_snd.tendsto (w,(0:ℝ))).comp (hb'.mono_right nhdsWithin_le_nhds)
  have hn : ∀ᶠ n in atTop, (b n).2 ≠ 0 := hb'.eventually self_mem_nhdsWithin
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hm.eventually hw).and (hb.eventually hw))
  let l (n : ℕ) := n+N
  have hl : Tendsto l atTop atTop := tendsto_add_atTop_nat N
  let x (n : ℕ) := (b (l n)).1 + (b (l n)).2 • v
  let y (n : ℕ) := (b (l n)).1
  let θ (n : ℕ) := (b (l n)).2
  have hx (n : ℕ) : PhiPlane a hₐ (x n) := (hN (l n) (Nat.le_add_left _ _)).1
  have hy (n : ℕ) : PhiPlane a hₐ (y n) := (hN (l n) (Nat.le_add_left _ _)).2
  have hc' : Chord θ x y w v := Chord.directional v (hl.eventually hn) (ht.comp hl) (hb.comp hl)
  let u := fun n => (hx n).toPosition
  let p := fun n => (hy n).toPosition
  filter_upwards [ae_restrict_mem (h.safeSet_meas hj),
    ae_restrict_of_ae (h.toPosition.restored_chord a.surface_coupled u p hc')] with z hz hs
  have hg := h.safe_good (show restore W z ∈ h.safe j from hz)
  have he := h.toPosition.initial_chord u p hc' hg.1 hs
  have hp := h.velocity_chord (restore W z) hx hy hc'
    ⟨hc'.ne,h.base_cont hg.1 hx hc'.fst hs.fst,h.base_cont hg.1 hy hc'.snd hs.snd,he⟩ hj hg.2
  apply (tendsto_add_atTop_iff_nat N).mp
  refine hp.vel.congr fun i => ?_
  change (θ i)⁻¹ • _ = (θ i)⁻¹ • (extended a hₐ j (x i) z - extended a hₐ j (y i) z)
  rw [extended,extended,dif_pos (hx i),dif_pos (hy i)]

def tangentJet (j : ℕ) (z : ℕ → Ω) : Input →ₗ[ℝ] UnitTorusOperator :=
  Tangent.onBasis (Module.finBasis ℝ Input) (h.rate j) z

include hj in
theorem tangentJet_eq (hw : ∀ᶠ u in 𝓝 w, PhiPlane a hₐ u) (v : Input) :
    ∀ᵐ z ∂(P₀).restrict (h.safeSet j), h.tangentJet j z v = h.rate j v z :=
  (h.strict hj hw).linear _ v

end PhiPlane
end Critical.Shield.Prescribed
