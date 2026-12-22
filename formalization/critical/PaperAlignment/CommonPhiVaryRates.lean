import PaperAlignment.CommonPhiVaryOpen
import Critical.TangentBlend

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVaryRatesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent Alarm
open scoped ContDiff
open Lifts (MatrixData)
namespace MovingCap
local notation "Args" => (ℝ × State) × MatrixData
variable {C θ : ℝ} {j : ℕ} (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j)

def amplitudeRate (n C : ℝ) (z : Args) := C*z.1.2.2.1*n^(-1/200:ℝ)
def biasRate (n C : ℝ) (z : Args) := C*z.1.2.2.1^2*n^(-1/200:ℝ)
def drift (z : Args) := coefficient (G (0,0,z.2)) * z.1.2.2.1^2
def Rates (n θ C : ℝ) (z : Args) : Set Args :=
  {u | |u.1.2.1| * Tangent.Radii.radius n n θ 0 ^ 2 ≤ 2*n ∧
    |u.1.2.2.1+drift z| ≤ biasRate n C z ∧ ‖u.1.2.2.2‖ ≤ amplitudeRate n C z}

def SpeedLimit (n C : ℝ) : Set Args :=
  {u | u.1.1 = 1 ∧ u.2 = 0 ∧ ‖u.1.2.2.2‖ ≤ C*(64/n)*n^(-1/200:ℝ)}

private theorem avg_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} {r b K : ℝ} (hu : ‖u‖ ≤ K) (hv : ‖v‖ ≤ K)
    (hr : 0 ≤ r) (hb : 0 ≤ b) (ht : r+b = 1) : ‖r • u+b • v‖ ≤ K := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hr,Real.norm_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu hr)
    (mul_le_mul_of_nonneg_left hv hb)).trans_eq (by rw [←add_mul,ht,one_mul])

theorem speed_convex : Convex ℝ (SpeedLimit n C) := by
  intro u hu v hv r b hr hb ht
  refine ⟨?_,?_,avg_norm hu.2.2 hv.2.2 hr hb ht⟩
  · change r*u.1.1+b*v.1.1 = 1
    rw [hu.1,hv.1,mul_one,mul_one,ht]
  change r • u.2+b • v.2 = (0:MatrixData)
  rw [hu.2.1,hv.2.1,smul_zero,smul_zero,add_zero]

theorem rates_convex (z : Args) : Convex ℝ (Rates n θ C z) := by
  intro u hu v hv r b hr hb ht
  refine ⟨?_,?_,avg_norm hu.2.2 hv.2.2 hr hb ht⟩
  · change |r*u.1.2.1+b*v.1.2.1| * _ ≤ _
    have hh := add_le_add (mul_le_mul_of_nonneg_left hu.1 hr)
      (mul_le_mul_of_nonneg_left hv.1 hb)
    rw [←add_mul r b,ht,one_mul] at hh
    refine le_trans (mul_le_mul_of_nonneg_right (abs_add_le _ _) (sq_nonneg _)) ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg hb,add_mul,mul_assoc,mul_assoc b]
    exact hh
  change |r*u.1.2.2.1+b*v.1.2.2.1+drift z| ≤ _
  rw [show r*u.1.2.2.1+b*v.1.2.2.1+drift z =
    r • (u.1.2.2.1+drift z) + b • (v.1.2.2.1+drift z) by
      simp only [smul_eq_mul]; linear_combination -(drift z)*ht,← Real.norm_eq_abs]
  exact avg_norm ((Real.norm_eq_abs _).le.trans hu.2.1) ((Real.norm_eq_abs _).le.trans hv.2.1) hr hb ht

theorem drift_cont {z : Args} (hz : Real.sqrt (G (0,0,z.2)).det ≠ 0) : ContinuousAt drift z := by
  have hc : Continuous (fun z : Args => G (0,0,z.2)) := by
    apply continuous_matrix
    intro i k
    simp only [G,Matrix.of_apply]
    fun_prop
  unfold drift coefficient
  have hd : Continuous (fun z : Args => z.1.2.2.1^2) := by fun_prop
  exact ((continuousAt_const : ContinuousAt (fun _ : Args => TwoLoop.Return.d₀) z).div
    (Real.continuous_sqrt.comp hc.matrix_det).continuousAt hz).mul hd.continuousAt

end MovingCap
end Critical.Shield.Prescribed
