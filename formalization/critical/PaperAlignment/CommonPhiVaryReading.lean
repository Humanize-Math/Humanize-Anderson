import PaperAlignment.CommonPhiRefSite
import PaperAlignment.CommonPhiVaryPrincipal

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVaryReadingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "𝓧" => Charts a

variable (hs : -s ∈ a.grid.arc j)

/- Actual damped observation in (L,c,q,G-I,Gₐ-I) coordinates. The extension
by zero is used only to state neighborhood limits on the ambient space. -/
open Classical in
def monitor (σ : ℝ) (f : UnitTorusL2) (d : Args) :=
  if hd : d ∈ admissible a then
    ((plane (a:=a) ⟨d,hd⟩).exposure hj hs).average (Seed.product P) σ f
  else 0

def bare (d : Args) : State := (d.1.2.1,Real.sqrt d.1.2.2.1,d.1.2.2.2)

def slope (v : State) : Args := ((1,v),0)

theorem bare_cont : Continuous bare := by unfold bare; fun_prop

theorem monitor_eq {d : Args} (hd : d ∈ admissible a)
    {w : Input} {hₐ : matrixCube Gₐ (1/8)} (h : PhiPlane a hₐ w)
    (hu : PhysicalCap.fromVariance d.1 = w) (hg : G (0,0,d.2) = Gₐ)
    (σ : ℝ) (f : UnitTorusL2) :
    monitor hj hs σ f d = (h.exposure hj hs).average (Seed.product P) σ f := by
  subst Gₐ w
  rw [monitor,dif_pos hd]

theorem motion_eq {d : Args} (hd : d ∈ admissible a) (v : State) (t : ℝ) :
    PhysicalCap.fromVariance (d + t • slope v).1 = ray d.1.1 (bare d) v t := by
  have hh : 0 < d.1.2.2.1 := hd.1.1
  change input (d.1.1+t*1) (d.1.2.1+t*v.1,Real.sqrt (d.1.2.2.1+t*v.2.1),d.1.2.2.2+t • v.2.2) =
    input (d.1.1+t) (along (bare d) v t)
  rw [mul_one,along,bare,Real.sq_sqrt hh.le]

theorem reference_eq (d : Args) (v : State) (t : ℝ) :
    G (0,0,(d+t • slope v).2) = G (0,0,d.2) := by
  change G (0,0,d.2+t • (0:MatrixData)) = _
  rw [smul_zero,add_zero]

theorem approaching {d : 𝓧} {b : ℕ → 𝓧} (ht : Tendsto b atTop (𝓝 d)) :
    PhiPlane.Approaching (fun i => reference (b i)) (reference d) := by
  exact ⟨fun i => ‖(b i).val.2-d.val.2‖,
    tendsto_iff_norm_sub_tendsto_zero.mp (continuous_subtype_val.snd.continuousAt.tendsto.comp ht),
    fun i => ⟨norm_nonneg _,variation (b i) d⟩⟩

end MovingCap
end Critical.Shield.Prescribed
