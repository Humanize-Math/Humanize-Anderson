import Critical.AnnulusHeatGrid
import Critical.OriginTapes
import Critical.TransitEndDrift

/-! The physical constant noise direction and its mass counterpart. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularConstantStartBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 330000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance annularConstantStartSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularConstantStartBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open Tangent.Cylindrical.Local
open Shot (constantDirection)
open scoped ScoreNoise

theorem unit_probe : probeCell univ MeasurableSet.univ = torusConstantNoiseTest 1 := by
  apply Lp.ext
  filter_upwards [probeCell_ae univ MeasurableSet.univ,
    torusConstantNoiseTest_coe (L:=1)] with x hx ht
  simp only [hx,ht,indicator_of_mem (mem_univ _),inv_one,one_pow]

theorem constant_zero (j : ℕ) :
    coord (j+1) 0 (constantDirection j) = torusConstantNoiseTest 1 := by
  rw [show coord (j+1) 0 (constantDirection j) = constantDirection j 0 from coord_apply _ 0,
    constantDirection,oneSlot_apply,if_pos rfl,unit_probe]

theorem constant_silent (j l : ℕ) :
    coord (j+1) (l+1) (constantDirection j) = 0 := by
  rw [coord]
  split
  · rename_i hi
    change oneSlot 0 (probeCell univ MeasurableSet.univ) ⟨l+1,hi⟩ = 0
    rw [oneSlot_apply,if_neg (by simp)]
  rfl

theorem smoothed_constant (j : ℕ) :
    h.rawMap (h.combined (coord (j+1)) 0 (constantDirection j) 0) = w.2.1.2.1 • (1:Field) := by
  change w.2.1.2.1 • (Complex.ofRealCLM.compLeftContinuousCompact UnitTorus)
    ((h.channels 0 0).lift (coord (j+1) 0 (constantDirection j))).val = _
  rw [constant_zero]
  congr 1
  refine ContinuousMap.ext fun x => ?_
  change (⟪torusConstantNoiseTest 1,φ.test h.data.i.positive x⟫_ℝ : ℂ) = (1:ℂ)
  have he : ⟪torusConstantNoiseTest 1,φ.test h.data.i.positive x⟫_ℝ = 1 :=
    unitTorusConstant_inner_microscopicNoiseTest h.data.i.positive φ.radius_nonneg
      (φ.smooth.of_le (by simp)) φ.support φ.bounded φ.mass x
  rw [he,Complex.ofReal_one]

def uniformInput (v : ℝ) : Input := (0,(v,0,0),0)

theorem constant_initial (j : ℕ) :
    ∀ᵐ z ∂ν₀, h.Dry z →
      h.jointRate (coord (j+1)) 0 z (constantDirection j) = ((-w.2.1.2.1:ℝ):ℂ) • 1 := by
  have hp := (h.observed (coord (j+1)) (Nat.zero_le _)).and (h.accurate 0)
  filter_upwards [hp] with z hz
  intro hs
  obtain ⟨θ,a,ht,ha,ch⟩ := restricted_path (h.shifts_tape 0) (h.measured_tape 0) hp
    (h.tape 0 z) (h.combined (coord (j+1)) 0 (constantDirection j))
  have l := h.leg (Nat.zero_le _) hz.1 (fun n => (ha n).1) ht ch
  have he := h.initial_range l hs (h.raw_initial_chord hz.2 (fun n => (ha n).2) ch)
  rw [h.smoothed_constant,← neg_smul,multiplication_one] at he
  exact he

theorem uniform_mask {l : ℕ} (z : ℕ → Ω) (D : Operator) (c : ℝ) :
    h.maskRate l z (uniformInput c) D = h.maskRate l z 0 D := by
  have he : kineticJet (uniformInput c).2.1 = kineticJet (0:Input).2.1 := by
    ext f : 1
    have hz (x : State) (hx : kinetic x = 0) : kineticJet x f = 0 :=
      norm_le_zero_iff.mp ((kineticJet_bound x f).trans (by rw [hx,norm_zero,mul_zero,zero_mul]))
    exact (hz _ rfl).trans (hz _ rfl).symm
  have hr : h.vectorRate l z (uniformInput c) D = h.vectorRate l z 0 D := by
    funext x i
    simp only [vectorRate,slope,he]
  have ho : h.outputRate l z (uniformInput c) D = h.outputRate l z 0 D := by
    funext x
    simp only [outputRate,hr]
  simp only [maskRate,ho]

end Room
end Gauge
end Critical.Shield.Method.Vary
