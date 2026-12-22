import PaperAlignment.CommonPhiCapAverage

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiCapLimitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent VaryMatrix
open scoped ContinuousMap

/-- Interior chart for the unclipped physical parameters at fixed
reference. We use the same chart on both sides of each radius. -/
abbrev PhiInputs (a : Gauge W φ m B n) (hₐ : matrixCube Gₐ (1/8)) :=
  {w : Input // ∀ᶠ u in 𝓝 w, PhiPlane a hₐ u}

namespace PhiInputs
variable {hₐ : matrixCube Gₐ (1/8)} {X : ℝ} (p : a.Account X)
  {j : ℕ} (hj : j ≤ a.grid.k)
local notation "α₀" => matrixHeat Gₐ hₐ
local notation "𝓧" => PhiInputs a hₐ
local notation "𝓘" => Subtype (a.grid.arc j)

def plane (d : 𝓧) : PhiPlane a hₐ d.val := d.property.self_of_nhds

theorem price_cont (a : Gauge W φ m B n) (X : ℝ) (w : Input) :
    Continuous (fun z : Input × ℝ => PhiPlane.facePrice a X w z.1 z.2) := by
  unfold PhiPlane.facePrice time
  fun_prop

include p in
theorem mean_joint :
    Continuous (fun z : 𝓧 × 𝓘 => (plane z.1).faceMean hj z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let w := z.1.val
  let Y := fun y : 𝓧 × 𝓘 => (y.1.val,y.2.val)
  have hy : Continuous Y :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  let M := (plane z.1).faceMean hj
  have hm := (((plane z.1).face_continuous hj).comp continuous_snd :
    Continuous (fun y : 𝓧 × 𝓘 => M y.2)).tendsto z
  have hz : Tendsto (fun y : 𝓧 × 𝓘 => PhiPlane.facePrice a X w y.1.val y.2.val)
      (𝓝 z) (𝓝 0) := by
    have he : PhiPlane.facePrice a X w z.1.val z.2.val = 0 := by
      simp [PhiPlane.facePrice,w]
    rw [← he]
    exact ((price_cont a X w).comp hy).tendsto z
  have hd : Tendsto (fun y : 𝓧 × 𝓘 => (plane y.1).faceMean hj y.2 - M y.2)
      (𝓝 z) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hz)
    filter_upwards [((continuous_subtype_val.comp continuous_fst :
      Continuous (fun y : 𝓧 × 𝓘 => y.1.val)).tendsto z).eventually
        ((plane z.1).faceMean_cost hj p z.1.property)] with y h
    exact h (plane y.1) y.2
  simpa only [M,Function.comp_apply,sub_add_cancel,zero_add] using hd.add hm

def amplitude (d : 𝓧) (t : 𝓘) : ℝ := (plane d).capValue hj t

include p in
theorem amplitude_joint :
    Continuous (fun z : 𝓧 × 𝓘 => amplitude hj z.1 z.2) := by
  have ht : Continuous (fun u : 𝓧 × 𝓘 => -u.2.val) :=
    (continuous_subtype_val.comp continuous_snd).neg
  have hG := (FixedTrack.short_cont (α₀)).comp ht
  have hh := (Gauge.Shot.channel 0 0).continuous.comp
    ((mean_joint (hₐ:=hₐ) p hj).sub hG)
  have hc := (PhiPlane.normalizer_continuous hₐ 0 0).comp ht
  exact (FixedTrack.time_cont.comp ht).mul (Complex.continuous_re.comp (hc.smul hh))

end PhiInputs
end Critical.Shield.Prescribed
