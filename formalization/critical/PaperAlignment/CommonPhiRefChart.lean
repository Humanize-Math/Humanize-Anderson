import PaperAlignment.CommonPhiRefFace

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiRefChartFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Lifts (MatrixData)
namespace MovingCap
local notation "Args" => (ℝ × State) × MatrixData
variable {X : ℝ} (p : a.Account X) {j : ℕ} (hj : j ≤ a.grid.k)
local notation "𝓘" => Subtype (a.grid.arc j)

def admissible (a : Gauge W φ m B n) : Set Args :=
  {u | 0 < u.1.2.2.1} ∩ {u | ‖u.2‖ < 1/8} ∩
    {u | ∀ᶠ z in 𝓝 (PhysicalCap.fromVariance u.1), Position a z}

abbrev Charts (a : Gauge W φ m B n) := Subtype (admissible a)
local notation "𝓧" => Charts a

theorem admissible_open (a : Gauge W φ m B n) : IsOpen (admissible a) := by
  have hs : IsOpen {w : Input | ∀ᶠ u in 𝓝 w, Position a u} := by
    have hu : {w : Input | ∀ᶠ u in 𝓝 w, Position a u} =
        interior {w : Input | Position a w} := by
      ext w
      exact mem_interior_iff_mem_nhds.symm
    rw [hu]
    exact isOpen_interior
  exact ((isOpen_lt continuous_const (by fun_prop : Continuous (fun u : Args => u.1.2.2.1))).inter
    (isOpen_lt continuous_snd.norm continuous_const)).inter
    (hs.preimage (PhysicalCap.fromVariance_continuous.comp continuous_fst))

def reference (d : 𝓧) := G (0,0,d.val.2)
theorem reference_cube (d : 𝓧) : matrixCube (reference d) (1/8) :=
  Trajectory.Body.cube (0,0,d.val.2) d.property.1.2.le

def frozen (d d₀ : 𝓧) : PhiInputs a (reference_cube d₀) :=
  ⟨PhysicalCap.fromVariance d.val.1,d.property.2.mono fun _ h => ⟨h⟩⟩

theorem frozen_continuous (d₀ : 𝓧) : Continuous (fun d => frozen d d₀) :=
  (PhysicalCap.fromVariance_continuous.comp continuous_subtype_val.fst).subtype_mk _

theorem variation (d e : 𝓧) (i k : Fin 4) :
    |reference d i k - reference e i k| ≤ ‖d.val.2-e.val.2‖ := by
  rw [reference,reference,G,G,Matrix.of_apply,Matrix.of_apply,add_sub_add_left_eq_sub,
    ← Real.norm_eq_abs]
  exact norm_le_pi_norm (d.val.2-e.val.2) (Trajectory.Body.index i k)

def plane (d : 𝓧) := PhiInputs.plane (frozen d d)

theorem scale_continuous (a : Gauge W φ m B n) (j : ℕ) :
    Continuous (PhiPlane.refScale a j) := by
  have ht : Continuous (fun u : ℝ => time (-u)) := FixedTrack.time_cont.comp continuous_id.neg
  exact (ht.div_const _).mul ((continuous_const.add
    (continuous_const.div ht (fun u => (time_pos (-u)).ne'))).mul (ht.div_const _))

include p in
theorem moving_mean :
    Continuous (fun z : 𝓧 × 𝓘 => (plane z.1).faceMean hj z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let M := fun y : 𝓧 × 𝓘 => (PhiInputs.plane (frozen y.1 z.1)).faceMean hj y.2
  let F : 𝓧 × 𝓘 → PhiInputs a (reference_cube z.1) × 𝓘 := fun y => (frozen y.1 z.1,y.2)
  have hF : Continuous F := ((frozen_continuous z.1).comp continuous_fst).prodMk continuous_snd
  have hM' := (PhiInputs.mean_joint (hₐ:=reference_cube z.1) p hj).comp hF
  simp only [Function.comp_def,F] at hM'
  have hM : Continuous M := hM'
  have hc : Continuous (fun y : 𝓧 × 𝓘 =>
      PhiPlane.refScale a j y.2.val * ‖y.1.val.2-z.1.val.2‖) :=
    ((scale_continuous a j).comp (continuous_subtype_val.comp continuous_snd)).mul
      ((continuous_subtype_val.snd.comp continuous_fst).sub continuous_const).norm
  have hd : Tendsto (fun y : 𝓧 × 𝓘 => (plane y.1).faceMean hj y.2 - M y)
      (𝓝 z) (𝓝 0) := by
    have hh := hc.tendsto z
    simp only [sub_self,norm_zero,mul_zero] at hh
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall fun y => ?_) hh)
    exact (plane y.1).ref_mean hj (PhiInputs.plane (frozen y.1 z.1)) y.2
      (norm_nonneg _) (variation y.1 z.1)
  simpa only [sub_add_cancel,zero_add,plane,M] using hd.add (hM.tendsto z)

end MovingCap
end Critical.Shield.Prescribed
