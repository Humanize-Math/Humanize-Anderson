import PaperAlignment.CommonPhiShift
import Critical.AnnulusTapeFactor

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiTapeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace PhiPlane
open Gauge (amplification amplification_nonneg gateRate gateRate_nonneg historyExponent jitterRate
  jitter_nonneg jitter_control)
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z z' : ℕ → Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

open Tangent.Cylindrical
open Gauge.Room (motionBudget motionBudget_eq)
local instance commonPhiTapeRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonPhiTapeRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

def channels (j : ℕ) (i : Fin (j+1)) : Channel :=
  if i.val = 0 then ⟨φ,h.toPosition.data.i.ε,h.toPosition.data.i.positive⟩
  else ⟨m.d.φ,Real.sqrt (a.grid.t i),Real.sqrt_pos.mpr (a.grid.pos _)⟩

abbrev Tape (j : ℕ) := Channel.Bundle (h.channels j)

def tape (j : ℕ) := Channel.record W (h.channels j)

def Accurate (j : ℕ) (z : ℕ → Ω) : Prop :=
  ∀ i, (h.tape j z i).val = realSample (Seed.copy W i.val)
    (h.channels j i).φ (h.channels j i).ε z

theorem accurate (j : ℕ) : ∀ᵐ z ∂P₀, h.Accurate j z :=
  Channel.read_all W (h.channels j)

theorem measured_tape (j : ℕ) : Measurable (h.tape j) :=
  Channel.record_measurable W (h.channels j)

theorem shifts_tape (j : ℕ) : Rich ((P₀).map (h.tape j)) :=
  Channel.record_rich W (h.channels j)

variable {z z' : ℕ → Ω} (hz : h.Accurate j z) (hz' : h.Accurate j z')
local notation "Δ" => dist (h.tape j z) (h.tape j z')

set_option maxHeartbeats 96000 in
private theorem bundle_dist {n : ℕ} {a : Fin n → Channel} (x y : Channel.Bundle a)
    (i : Fin n) (u : UnitTorus) : ‖(x i).val u - (y i).val u‖ ≤ dist x y := by
  rw [← dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist (f:=(x i).val) (g:=(y i).val) u).trans
    (dist_le_pi_dist x y i)

include hz hz' in
theorem tape_dist (i : Fin (j+1)) (x : UnitTorus) :
    |(realSample (Seed.copy W i.val) (h.channels j i).φ (h.channels j i).ε z) x -
      (realSample (Seed.copy W i.val) (h.channels j i).φ (h.channels j i).ε z') x| ≤ Δ := by
  rw [← hz i,← hz' i,← Real.norm_eq_abs]
  exact bundle_dist (a:=h.channels j) (h.tape j z) (h.tape j z') i x

include hz hz' in
theorem tape_aux (i : ℕ) (hi : i < j) (x : UnitTorus) :
    |m.input W a.grid ⌊n⌋₊ i (restore W z) x - m.input W a.grid ⌊n⌋₊ i (restore W z') x| ≤
      a.grid.t (i+1)*((⌊n⌋₊:ℝ)⁻¹*Δ) := by
  have ht := a.grid.pos (i+1)
  have he := h.tape_dist hz hz' ⟨i+1,Nat.succ_lt_succ hi⟩ x
  simp only [channels,Nat.succ_ne_zero,↓reduceIte] at he
  rw [Method.input,Method.input,aux_apply,aux_apply,← mul_sub,abs_mul,
    Real.sq_sqrt ht.le,abs_of_nonneg (by positivity : 0 ≤ (⌊n⌋₊:ℝ)⁻¹*a.grid.t (i+1))]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (⌊n⌋₊:ℝ)⁻¹*a.grid.t (i+1))).trans_eq
    (by ring)

include hz hz' in
theorem tape_initial :
    ‖h.allowed.base.V (restore W z) - h.allowed.base.V (restore W z')‖ ≤
      ‖coupling h.toPosition.data.i.strength h.toPosition.data.i.ε‖*Δ := by
  rw [Allowed.base,Seed.potential,Seed.potential,restore_field,restore_field]
  refine ((Gauge.Clipping.initial_lip B h.toPosition.data.i.strength h.toPosition.data.i.ε (h.toPosition.data.c-1)).dist_le_mul
    (φ.sample (Seed.copy W 0) h.toPosition.data.i.ε z) (φ.sample (Seed.copy W 0) h.toPosition.data.i.ε z')
    |>.trans ?_) |>.trans' (le_of_eq (dist_eq_norm _ _).symm)
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [dist_eq_norm]
  refine (ContinuousMap.norm_le _ dist_nonneg).mpr ?_
  intro x
  have he := h.tape_dist hz hz' 0 x
  rw [ContinuousMap.sub_apply,show φ.sample (Seed.copy W 0) h.toPosition.data.i.ε z x -
    φ.sample (Seed.copy W 0) h.toPosition.data.i.ε z' x =
      (((φ.sample (Seed.copy W 0) h.toPosition.data.i.ε z x).re -
        (φ.sample (Seed.copy W 0) h.toPosition.data.i.ε z' x).re : ℝ):ℂ) by
          apply Complex.ext <;> simp [φ.sample_real],Complex.norm_real,Real.norm_eq_abs]
  exact he

theorem potential_pair (hj : j ≤ a.grid.k) (hz : h.Accurate j z) (hz' : h.Accurate j z') :
    dist (h.phase j (restore W z)) (h.phase j (restore W z')) ≤ motionBudget a * Δ := by
  have hu : ‖coupling h.toPosition.data.i.strength h.toPosition.data.i.ε‖ ≤ 8 := by
    change ‖h.toPosition.data.g‖ ≤ 8
    rw [Real.norm_of_nonneg ((div_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)).trans h.toPosition.coupling_min)]
    exact h.toPosition.coupling_max
  have hi := (h.tape_initial hz hz').trans (mul_le_mul_of_nonneg_right hu dist_nonneg)
  rw [dist_eq_norm,motionBudget_eq,mul_assoc]
  refine (paired_exp h z z' hj (by positivity) hi (h.tape_aux hz hz')).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [add_mul]
  have hh := jitter_nonneg
  have hm := q.setup.nonneg
  refine add_le_add (le_refl _) ?_
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity)

theorem potential_factor (hj : j ≤ a.grid.k) :
    ∃ V : h.Tape j → Operator, LipschitzWith (motionBudget a) V ∧
      ∀ᵐ z ∂P₀, V (h.tape j z) = h.phase j (restore W z) := by
  exact (h.shifts_tape j).factor (S:={z | h.Accurate j z}) (h.measured_tape j)
    (h.accurate j) (fun _ hz _ hz' => h.potential_pair hj hz hz')

#print axioms potential_factor
end PhiPlane
end Critical.Shield.Prescribed
