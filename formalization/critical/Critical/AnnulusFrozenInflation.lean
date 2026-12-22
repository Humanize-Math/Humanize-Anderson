import Critical.AnnulusFrozenSaturation
import Critical.AnnulusEvenBoard
import Critical.AnnulusEvenWalk

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenInflationInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot
open scoped ContinuousMap


open VaryMatrix
namespace Room
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "n₀" => (⌊A⌋₊:ℝ)





private theorem inflate (hM : 103 < m.H) {η t : ℝ} (ht : 0 < t) (hn : 0 ≤ η) :
    responseGain m * (2*(2*m.H+1+1)*(137*η*(t/(δ₀)))) ≤
      gateRate m switch_exists.choose*t*η := by
  let L := switch_exists.choose
  have hL : 0 ≤ L := switch_exists.choose_spec.1.le
  let c := (δ₀)
  have hc : 0 < c := mul_pos (by norm_num) q.setup.pos
  have hx : c ≤ 1/8 := q.setup.small
  have hm := m.pos
  have h₁ : 2*(2*m.H+1+1)*137 / m.H ≤ 17*(2*m.H+1+6*c) / c := by
    rw [div_le_div_iff₀ hm hc]
    nlinarith only [hM,hx,hc,hm]
  have h₂ : L/m.H*(2*(2*m.H+1+1)*137) ≤ (L/m.H+L/c)*(17*(2*m.H+1+6*c)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (show 0 ≤ L/m.H by positivity)) (by positivity))
    convert mul_le_mul_of_nonneg_left h₁ hL using 1 <;> ring
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂
    (by positivity : 0 ≤ 2*L)) (by positivity : 0 ≤ t*η/c)
  change 2*L*(L/m.H)*(2*(2*m.H+1+1)*(137*η*(t/c))) ≤
    2*L*((L/m.H+L/c)*(17/c*(2*m.H+1+6*c)))*t*η
  convert h₃ using 1 <;> ring

theorem capped_update (hM : 103 < m.H) (hj : j < s.grid.k) (z : ℕ → Ω)
    {v : Input} {D : Op} {η : ℝ} (hv : ‖v‖ * s.reserve ≤ η) (hd : ‖D‖ ≤ η) :
    ‖s.update j (h.maskRate j z v D)‖ ≤ amplification m * η := by
  have ht := s.grid.pos (j+1)
  have he := (norm_nonneg _).trans hd
  have hl := gateRate_nonneg m switch_exists.choose_spec.1.le
  have hm := m.pos
  refine (update_norm s j _ (mul_nonneg (mul_nonneg hl ht.le) he) ?_).trans_eq ?_
  · intro x
    exact (h.capped_rate hj z v D x).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (price_velocity hj hv hd) (by positivity))
      (responseGain_nonneg _)).trans (inflate hM ht he))
  unfold amplification priceAt
  field_simp
  ring

theorem capped_jet (hj : j ≤ s.grid.k) (z : ℕ → Ω) (v : Input) (hM : 103 < m.H) :
    ‖h.jet v s.surface j z‖ ≤ (1+amplification m)^j *
      (‖v‖ * s.reserve + ‖h.initialJet v s.surface z‖) := by
  induction j with
  | zero =>
    rw [pow_zero,one_mul]
    exact le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) s.reserve_pos.le)
  | succ j ih =>
    let U := ‖v‖ * s.reserve + ‖h.initialJet v s.surface z‖
    have hh := amplification_nonneg m
    have hu : ‖v‖ * s.reserve ≤ U := le_add_of_nonneg_right (norm_nonneg _)
    have h₀ : 0 ≤ U := (mul_nonneg (norm_nonneg _) s.reserve_pos.le).trans hu
    have hv : ‖v‖ * s.reserve ≤ (1+amplification m)^j*U :=
      hu.trans (le_mul_of_one_le_left h₀ (one_le_pow₀ (le_add_of_nonneg_right hh)))
    have hd := ih (Nat.le_of_succ_le hj)
    change ‖h.jet v s.surface j z + s.update j (h.maskRate j z v (h.jet v s.surface j z))‖ ≤ _
    refine ((norm_add_le _ _).trans (add_le_add hd (h.capped_update hM hj z hv hd))).trans_eq ?_
    unfold U
    ring

theorem capped_tangent (hj : j ≤ s.grid.k) (hg : ‖w.2.1.2.1‖ ≤ 1)
    (hM : 103 < m.H) (z : ℕ → Ω) (v : Input) :
    ‖h.tangentJet j z v‖ ≤ basisCharge * (1+amplification m)^s.grid.k * ‖v‖ * h.firstWeight z := by
  have hh := amplification_nonneg m
  have hz := h.firstWeight_nn z
  have h₁ : ∀ u : Input, ‖h.jet u s.surface j z‖ ≤
      ‖u‖*((1+amplification m)^s.grid.k*h.firstWeight z) := by
    intro u
    refine (h.capped_jet hj z u hM).trans ?_
    have he := h.initial_size hg u z
    have hu : 0 ≤ ‖u‖ * s.reserve + ‖h.initialJet u s.surface z‖ :=
      add_nonneg (mul_nonneg (norm_nonneg _) s.reserve_pos.le) (norm_nonneg _)
    exact (mul_le_mul (pow_le_pow_right₀ (le_add_of_nonneg_right hh) hj)
      he hu (by positivity)).trans_eq (by ring)
  refine (Tangent.Even.basis_price (Module.finBasis ℝ Input) (fun u => h.jet u s.surface j)
    z v h₁).trans_eq ?_
  unfold basisCharge
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
