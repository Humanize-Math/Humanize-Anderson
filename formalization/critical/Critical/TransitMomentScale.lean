import Critical.TransitMomentStable
import Critical.LocalMaskRadius

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitMomentScaleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem slot_geometry
    (hj : j₀ < s.grid.k) (ha : 32 ≤ A) (hf : φ.radius ≤ A)
    (hd : m.dependency ≤ A) (hφ : m.d.φ.radius ≤ A)
    (hw : A ≤ -w.1) (hy : -A/100 ≤ y) :
    ∃ n b : ℕ, 0 < n ∧ 1/(n:ℝ) ≤ Real.sqrt (a₀).S ∧
      (n:ℝ)*Real.sqrt (a₀).S ≤ 2 ∧ ((((2*b+1)^4:ℕ):ℝ) ≤ A^20) ∧
      0 < h.slotWidth hj p.arc ∧
      2*(2*h.slotWidth hj p.arc + m.padding φ h.data.i s.grid j₀) ≤ (b:ℝ) / (n:ℝ) := by
  let r := Real.sqrt (a₀).S
  have hr : 0 < r := Real.sqrt_pos.mpr (a₀).positive
  have hr' : r ≤ 1 := Real.sqrt_le_one.mpr (h.shot_unit hj p.arc)
  have hp := s.pos
  have h₀ : 1 ≤ A := by linarith only [ha]
  let n := ⌈1/r⌉₊
  let b := ⌈A^4⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hN : 1 ≤ (n:ℝ)*r := (div_le_iff₀ hr).mp (Nat.le_ceil _)
  have hN' : (n:ℝ)*r ≤ 2 := by
    have hh := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/r)).le
    exact (mul_le_mul_of_nonneg_right hh hr.le).trans (by
      rw [add_mul,div_mul_cancel₀ _ hr.ne'];linarith only [hr'])
  have ht : Real.sqrt (s.grid.t (j₀+1)) ≤ 2*r := by
    have hv := (Room.shot_step hj).trans (mul_le_mul_of_nonneg_left
      (h.shot_before hj p.arc) (by norm_num))
    apply (Real.sqrt_le_sqrt hv).trans
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) hr.le
  have hi : h.data.i.ε ≤ r := by
    rw [Room.data,record_scale]
    unfold r
    rw [p.contact_exp h]
    apply Real.le_sqrt_of_sq_le
    rw [sq,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hw,hy,hp])
  have hg : m.padding φ h.data.i s.grid j₀ ≤ 2*A*r := by
    apply max_le
    · exact (mul_le_mul hi hf φ.radius_nonneg hr.le).trans (by nlinarith only [hr,hp])
    · exact (mul_le_mul ht hφ m.d.φ.radius_nonneg (by positivity)).trans_eq (by ring)
  have hh : 0 < (⌊A⌋₊:ℝ) := s.rolling_good.2.1.1
  have hcost : 0 ≤ m.cost s.grid ⌊A⌋₊ j₀ :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_pos m.factor_pos hh).le (Real.sqrt_nonneg _)
  have hstep : m.cost s.grid ⌊A⌋₊ j₀ ≤ m.cost s.grid ⌊A⌋₊ (j₀+1) := by
    rw [m.cost_step]
    exact le_add_of_nonneg_right (mul_nonneg (mul_pos m.factor_pos hh).le (Real.sqrt_nonneg _))
  have hs : h.slotWidth hj p.arc ≤ 3*A^2*r := by
    have hc := (hstep.trans (m.cost_bound s.grid hh _ hj)).trans
      (mul_le_mul (mul_le_mul hd (Nat.floor_le hp.le) hh.le hp.le) ht
        (Real.sqrt_nonneg _) (by positivity))
    exact (add_le_add (le_refl (A^2*r)) hc).trans_eq (by ring)
  refine ⟨n,b,hn,(div_le_iff₀' (by positivity : 0 < (n:ℝ))).mpr hN,hN',?_,
    add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hp) hr) hcost,?_⟩
  · have hb : (b:ℝ) ≤ A^4+1 := (Nat.ceil_lt_add_one (by positivity)).le
    push_cast
    rw [show A^20 = (A^5)^4 by ring]
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hb,one_le_pow₀ (n:=4) h₀,mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ A^4)]
  · rw [le_div_iff₀ (by positivity : 0 < (n:ℝ))]
    have h₁ : 2*(2*h.slotWidth hj p.arc+m.padding φ h.data.i s.grid j₀) ≤ 16*A^2*r := by
      linarith only [hs,hg,mul_le_mul_of_nonneg_right (le_self_pow₀ h₀ (by decide : (2:ℕ) ≠ 0)) hr.le]
    apply (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (n:ℝ))).trans
    apply le_trans _ (Nat.le_ceil (A^4))
    have hj' : 32 ≤ A^2 := ha.trans (le_self_pow₀ h₀ (by decide))
    linarith only [mul_le_mul_of_nonneg_left hN' (by positivity : 0 ≤ 16*A^2),
      mul_le_mul_of_nonneg_left hj' (sq_nonneg A)]

end Gauge.Shot
end Critical.Shield.Method.Vary
