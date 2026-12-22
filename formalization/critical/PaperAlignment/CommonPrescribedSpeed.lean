import PaperAlignment.CommonPrescribedPosition
import PaperAlignment.CommonPrescribedRay

/-! The physical length has velocity one.  The variance moves affinely. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedSpeedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "Input" => ℝ × State × State
open Method
def input (L : ℝ) (x : State) : Input := (-L,x,0)

def ray (L : ℝ) (x v : State) (t : ℝ) := input (L+t) (along x v t)

def speed (x v : State) : ℝ :=
  max 1 (max |v.1| (max (|v.2.1| / x.2.1) ‖v.2.2‖))

theorem speed_pos (x v : State) : 0 < speed x v :=
  zero_lt_one.trans_le (le_max_left _ _)

namespace Interior
variable (h : Interior a L x) (v : State) (hl : 1 < L) (hu : L < n+2)
include h

theorem limit_ray : Tendsto (ray L x v) (𝓝 0) (𝓝 (input L x)) := by
  have hc : Continuous (ray L x v) := by
    have hh := along_continuous x v
    unfold ray input
    fun_prop
  have he : ray L x v 0 = input L x := by rw [ray,add_zero,along_zero h.coupling]
  rw [← he]
  exact hc.tendsto 0

include hl hu in
theorem positions : ∀ᶠ t in 𝓝 (0:ℝ), Position a (ray L x v t) := by
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), L+t ∈ Ioo 1 (n+2) :=
    (show Continuous (fun t : ℝ => L+t) by fun_prop).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (by change L+0 ∈ Ioo _ _;rw [add_zero];exact ⟨hl,hu⟩))
  filter_upwards [hh,h.open_ray v] with t ht he
  constructor
  · simpa only [ray,input,neg_neg] using ht.1.le
  · simpa only [ray,input,neg_neg] using ht.2.le
  · simpa only [ray,input,neg_neg] using he.allowed

include hl hu in
theorem origin : Position a (input L x) := by
  simpa only [ray,add_zero,along_zero h.coupling] using
    (h.positions 0 hl hu).self_of_nhds

theorem distance : ∀ᶠ t in 𝓝 (0:ℝ), dist (ray L x v t) (input L x) ≤ |t| * speed x v := by
  filter_upwards [h.open_ray v] with t ht
  have hg := h.coupling
  have hp : 0 ≤ x.2.1^2+t*v.2.1 := (Real.sqrt_pos.mp ht.coupling).le
  have hh : |Real.sqrt (x.2.1^2+t*v.2.1) - x.2.1| ≤ |t| * (|v.2.1|/x.2.1) := by
    rw [← mul_div_assoc,le_div_iff₀ hg,← abs_mul]
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (Real.sqrt_nonneg (x.2.1^2+t*v.2.1))) (abs_nonneg _)).trans_eq ?_
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) hg.le),← abs_mul,mul_comm,← sq_sub_sq,
      Real.sq_sqrt hp,add_sub_cancel_left]
  rw [speed,mul_max_of_nonneg _ _ (abs_nonneg t),mul_one,
    mul_max_of_nonneg _ _ (abs_nonneg t),mul_max_of_nonneg _ _ (abs_nonneg t)]
  change dist (-(L+t),along x v t,(0:State)) (-L,x,(0:State)) ≤ _
  rw [Prod.dist_eq,Prod.dist_eq,dist_self]
  refine max_le_max ?_ (max_le ?_ (le_max_of_le_left (by positivity)))
  · rw [Real.dist_eq,neg_sub_neg,abs_sub_comm,add_sub_cancel_left]
  rw [along,Prod.dist_eq,Prod.dist_eq]
  refine max_le_max ?_ (max_le_max ?_ ?_)
  · rw [Real.dist_eq,add_sub_cancel_left,abs_mul]
  · rw [Real.dist_eq];exact hh
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]

end Interior

namespace Position
variable {w : Input} (h : Position a w)

theorem identify (g : Allowed a L x) (he : -w.1 = L) (hx : w.2.1 = x) (hₐ : matrixCube Gₐ (1/8)) :
    h.allowed.strip hₐ = g.strip hₐ := by
  subst L x
  rfl

end Position

#print axioms Interior.distance
end Critical.Shield.Prescribed
