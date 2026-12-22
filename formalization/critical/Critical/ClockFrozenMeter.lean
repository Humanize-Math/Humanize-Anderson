import Critical.ClockFrozenMatrix
import Critical.MeterScanField

/-! Infinitesimal readings at the physical kinetic matrix, independent of the anchor coordinate. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance frozenMeterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}

def matrixShift (g : Gauge W φ m B A) (N : ℝ) (w : Input) (a : State) :=
  Frozen.matrixDot (supply P) (g.scanField (-w.1) w.2.1 (-N/100)) (G w.2.1)
    (G (w.2.1+a)-G w.2.1) (-N/100)

def varianceShift (g : Gauge W φ m B A) (N : ℝ) (w : Input) (a : State) :=
  Frozen.varianceDot (supply P) (g.scanField (-w.1) w.2.1 (-N/100)) (G w.2.1)
    (G (w.2.1+a)-G w.2.1) (-N/100)

def clockShift (g : Gauge W φ m B A) (N : ℝ) (w : Input) (a : State) :=
  g.scanClock (-w.1) w.2.1 (-N/100) *
    (((g.scanMatrix (-w.1) w.2.1 (-N/100))⁻¹ * g.matrixShift N w a).trace/2 -
      g.varianceShift N w a / g.scanVar (-w.1) w.2.1 (-N/100))

theorem kinetic_change (x a : State) (i j : Fin 4) :
    |(G (x+a)-G x) i j| ≤ ‖kinetic a‖ := by
  rw [Matrix.sub_apply,G,G,Matrix.of_apply,Matrix.of_apply,add_sub_add_left_eq_sub]
  change |(x.2.2 (index i j) + a.2.2 (index i j)) - x.2.2 (index i j)| ≤ _
  rw [add_sub_cancel_left,← Real.norm_eq_abs]
  exact norm_le_pi_norm (kinetic a) _

theorem kinetic_symmetric (x a : State) (i j : Fin 4) :
    (G (x+a)-G x) i j = (G (x+a)-G x) j i := by
  rw [Matrix.sub_apply,Matrix.sub_apply,Trajectory.Body.symm _ i j,Trajectory.Body.symm x i j]

open TwoLoop.Return.Difference

theorem clock_shift_bound {Q H : KineticMatrix} {p v η : ℝ}
    (hn : 0 < N) (hG : matrixCube Q (1/32)) (hp : 1/(4*N) ≤ p)
    (hm : ∀ i j, |H i j| ≤ η/N) (hv : |v| ≤ η/N^2) :
    |Real.sqrt Q.det/(d₀*p) * ((Q⁻¹*H).trace/2 - v/p)| ≤ (64/d₀)*η := by
  have hh := abs_le.mp (det_control (by norm_num) le_rfl hG)
  have hg : 0 < Real.sqrt Q.det := by linarith only [hh]
  have hc : matrixCube Q (1/8) := fun i j => (hG i j).trans (by norm_num)
  obtain ⟨V,hV,_⟩ := TwoLoop.Return.Difference.factor (Real.sqrt_pos.mp hg) H
  have hw := relative_size le_rfl hc hV hm
  have hb : |V.trace| ≤ 4*(2*(η/N)) := by
    have hu := trace_cost_entry (V:=V) (Z:=0) (M:=2*(η/N))
      (by intro i j; simpa only [Matrix.zero_apply,sub_zero] using hw i j)
    simpa only [Matrix.trace_zero,sub_zero] using hu
  have he : Q⁻¹*H = V := by
    rw [← hV,← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (Real.sqrt_pos.mp hg).ne'),Matrix.one_mul]
  have ht := lt_of_lt_of_le (by positivity) hp
  have hi : p⁻¹ ≤ 4*N := (inv_le_comm₀ ht (by positivity)).mpr (by rwa [← one_div])
  have hd := d₀_range.1
  have hη : 0 ≤ η := le_trans (by positivity) ((le_div_iff₀ (sq_pos_of_pos hn)).mp hv)
  have h₁ : |Real.sqrt Q.det/(d₀*p)| ≤ 8*N/d₀ := by
    rw [abs_of_pos (by positivity : 0 < Real.sqrt Q.det/(d₀*p)),← div_div,
      div_right_comm,div_eq_mul_inv (Real.sqrt Q.det)]
    exact div_le_div_of_nonneg_right ((mul_le_mul (by linarith only [hh] : Real.sqrt Q.det ≤ 2)
      hi (by positivity) zero_le_two).trans_eq (by ring)) hd.le
  have h₂ : |(Q⁻¹*H).trace/2 - v/p| ≤ 8*η/N := by
    refine (abs_sub _ _).trans ?_
    rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_eq_mul_inv v,abs_mul,
      abs_of_pos (inv_pos.mpr ht)]
    refine (add_le_add (div_le_div_of_nonneg_right hb zero_le_two)
      (mul_le_mul hv hi (by positivity) (by positivity))).trans_eq ?_
    field_simp
    ring
  rw [abs_mul]
  exact (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)).trans_eq (by field_simp; ring)

end Gauge
end Critical.Shield.Method.Vary
