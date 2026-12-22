import Critical.FastWaveFinish
import Critical.FastTableApply

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastWavePhysicalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

def trajectory (p z : Record.Box) (k i : ℕ) (u : ℝ) : Coordinates.Kinetic :=
  matrix p z (segmentAt k i u)

def normalizedDirection (N : ℝ) (j : ℕ) (p z : Record.Box) (k : ℕ) : Coordinates.Kinetic :=
  (Meter.arcWeight N j p z k)⁻¹ • (GridLine.part k • N • secondChange p z)

theorem normalizedDirection_bound (hn : 0 < N) (j : ℕ) (p z : Record.Box) (k : ℕ) :
    ‖normalizedDirection N j p z k‖ ≤ 1 := by
  let W := Meter.arcWeight N j p z k
  have hw : 0 ≤ W := by unfold W Meter.arcWeight GridLine.part Secant.weight; positivity
  rcases hw.eq_or_lt with he|hw
  · have hh : Meter.arcWeight N j p z k = 0 := he.symm
    rw [normalizedDirection,hh,inv_zero,zero_smul,norm_zero]
    exact zero_le_one
  have hp : 0 ≤ GridLine.part k := by unfold GridLine.part; positivity
  change ‖W⁻¹ • GridLine.part k • N • secondChange p z‖ ≤ 1
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hw.le),inv_mul_le_iff₀ hw,mul_one,
    norm_smul,Real.norm_of_nonneg hp,norm_smul,Real.norm_of_nonneg hn.le]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) hp

theorem trajectory_deriv (hn : 0 < N) (hw : 0 < Meter.arcWeight N j p z k) (i : ℕ) (r : ℝ) :
    HasDerivAt (trajectory p z k i)
      ((Meter.arcWeight N j p z k / N) • normalizedDirection N j p z k) r := by
  have he : (Meter.arcWeight N j p z k / N) • normalizedDirection N j p z k =
      GridLine.part k • secondChange p z := by
    rw [normalizedDirection,smul_smul,smul_smul,smul_smul]
    congr 1
    field_simp
    ring
  rw [he]
  exact ((segment_derivative k i r).smul_const _).const_add _

variable {s} in
theorem Room.physical_frame (h : s.Room (-N,x,0)) (b : ℕ) :
    Meter.Frame (s.gridPhase b x) (kinetic x) := by
  have he : h.data.G = G (0,0,kinetic x) := h.point_eq.2.2
  have hd := h.principal_gridPhase b
  intro l
  rw [hd,matrixKinetic_eq_heat,Stay.D_wave,he]
  rfl

theorem table_frame (v : Gauge W φ m B (scale j))
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j))
    (hT : 0 < T) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T))
    (hi : i < k) (hu : u ∈ Icc (0:ℝ) 1) (b : ℕ) :
    Meter.Frame ((v.physicalTable p z c k i u).d b) (trajectory p z k i u) := by
  have hb : β ≤ 1 := by linarith only [q.short]
  have hu' := segment_mem hi hu
  let r := v.room_end
    (e.safe w hb hT (lt_add_one T) (_,_) ⟨hu',Ioo_subset_Icc_self (hd _ hu')⟩).toInside
    ((e.matrix_close hu').trans (w.small.trans hs))
  exact r.physical_frame b

end Gauge
end Critical.Shield.Method.Vary

