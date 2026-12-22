import Critical.TransitArcWaveColumn
import Critical.TransitArcOutputTail

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPlaneEnergyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


open Tangent LinearFlow LinearFlow.Meter TwoLoop.Physical Strip Alarm.OffBall
local notation "t₀" => radiusTime y
local notation "m₀" => refSum (radiusTime y) 0 (0:Grid 4)
variable {n : ℕ}


open TwoLoop.Return
variable {k : Grid 4} {t : ℝ}


local notation "E₀" => UnitTorusL2
local notation "μ" => (volume : Measure UnitTorus)
variable {R : ℝ} {a : UnitTorus}



local notation "e" => torusOperatorMode 1
variable (hj : s.grid.firstFace y < s.grid.k) {U : ℝ} (hu : 0 ≤ U)
    (hu' : U ≤ (h.contact p.bound p.arc).S*Real.sqrt (h.contact p.bound p.arc).S)
    (hr : s.IsoRitz h hj p.arc U)
    (hn : 0 < n) (hq : 1/(n:ℝ) ≤ Real.sqrt (h.contact p.bound p.arc).S)
    (hn' : (n:ℝ)*Real.sqrt (h.contact p.bound p.arc).S ≤ 2)


def waveCost (β : ℝ) := 2*(130/(β/2))*columnCost β

theorem waveCost_pos (h : 0 < β) : 0 < waveCost β := by
  have hp := phaseCost_pos (half_pos h)
  unfold waveCost columnCost
  positivity

include hu hu' hr hn hq hn' in
theorem phase_square (hk : lowProbe k) (z : ℕ → Ω) :
    |‖p.fixedColumn h k z‖^2 - p.outputSquare h z| ≤
      waveCost β*A^6*Real.sqrt (a₀).S := by
  have ht := h.shot_unit hj p.arc
  have hh := p.phase_column h hj hu hu' hr hn hq hn' hk z
  have hb := p.fixedColumn_norm h hk ht z
  have hb' := p.fixedColumn_norm h (k:=0) (.inl rfl) ht z
  rw [outputSquare,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact (mul_le_mul (add_le_add hb hb') hh (abs_nonneg _)
    (by have := q.beta; positivity)).trans_eq (by unfold waveCost; ring)

theorem wave_energy (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {y : ℝ}
      (p : s.Shot y) (h : s.Room w), A ≤ -w.1 → -A/100 ≤ y → y ≤ -3 →
      ∀ k, lowProbe k → ∀ z, ‖p.fixedColumn h k z‖ ≤ 130/(β/2) ∧
        |‖p.fixedColumn h k z‖^2 - p.outputSquare h z| ≤ waveCost β*A^6*Real.exp y := by
  filter_upwards [eventually_ge_atTop (32:ℝ),eventually_ge_atTop φ.radius,
    eventually_ge_atTop m.dependency,eventually_ge_atTop m.d.φ.radius,
    iso_decay W φ m B,
    late_tile (W:=W) (φ:=φ) (m:=m) (B:=B) 1] with A ha hf hd hφ hr hl
  intro s w y p h hw hy hy' k₀ hk₀ z
  let j := s.grid.firstFace y
  let t := (h.contact p.bound p.arc).S
  have ht : 0 < t := (h.contact p.bound p.arc).positive
  obtain ⟨k,hk,_⟩ := hl p hy
  have hj : j < s.grid.k := by rw [show j = _ from hk];exact p.inside hk
  have ht' : t ≤ 1 := h.shot_unit hj p.arc
  have he : Real.exp (-A) ≤ t := by
    rw [show t = _ from p.contact_exp h]
    exact Real.exp_le_exp.mpr (by linarith only [hy,ha])
  have hπ : 2*Real.pi*Real.sqrt t ≤ 1 := by
    have hh : t = Real.exp y ^ 2 := by rw [show t = _ from p.contact_exp h,sq,← Real.exp_add,two_mul]
    rw [hh,Real.sqrt_sq (Real.exp_pos _).le]
    have he' : Real.exp y ≤ (1:ℝ)/8 := by
      apply (Real.exp_le_exp.mpr hy').trans
      rw [Real.exp_neg,← one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      rw [show (3:ℝ) = 1+1+1 by norm_num,Real.exp_add,Real.exp_add]
      linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
        (by linarith only [Real.add_one_le_exp 1] : 2 ≤ Real.exp 1) 3]
    linarith only [mul_le_mul Real.pi_le_four he' (Real.exp_pos _).le (by norm_num)]
  obtain ⟨U,hu,hu',hv⟩ := hr h hj p.arc hπ

  obtain ⟨n,b,hn,hq,hN,hM,hR,hb⟩ := p.slot_geometry h hj ha hf hd hφ hw hy
  have hu₁ : U ≤ t*Real.sqrt t := by
    have hh := mul_self_le_mul_self (Real.exp_pos _).le he
    rw [← Real.exp_add] at hh
    exact hu'.trans ((Real.exp_le_exp.mpr (by linarith only [ha])).trans
      (hh.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
        (by rw [sq]; exact mul_le_of_le_one_left ht.le ht')) ht.le)))
  have ht'' : Real.sqrt t = Real.exp y := by
    rw [show t = _ from p.contact_exp h,two_mul,Real.exp_add,← sq,
      Real.sqrt_sq (Real.exp_pos _).le]
  refine ⟨p.fixedColumn_norm h hk₀ ht' z,?_⟩
  rw [← ht'']
  exact p.phase_square h hj hu hu₁ hv hn hq hN hk₀ z

end Gauge.Shot
end Critical.Shield.Method.Vary
