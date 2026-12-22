import PaperAlignment.ShapeChordRemote

/-! Initial insertion bound for the full variation. In the decision rate
the only unbounded input direction is the change of kinetic tensor. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 840000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ ρ : UnitTorusMollifier}
  {β N K B J A : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open MeanPath Outer.Start
variable {w v : Input} {s : Gauge W ρ m B A} {z : ℕ → Ω}

open Shot Tangent Tangent.Match Tangent.Radii Tangent.Origin TwoLoop.Physical Outer.Residual
variable {j : ℕ} (h : s.Room w)
local notation "Op" => UnitTorusOperator

def chordGain (m : Method q.setup) : ℝ := q.setup.M * crudeGain m

theorem chordGain_nonneg (m : Method q.setup) : 0 ≤ chordGain m :=
  mul_nonneg q.setup.nonneg (crudeGain_nonneg m)

theorem chord_mask (hj : j < s.grid.k) (z : ℕ → Ω) {v : Input} {D : Op}
    {Y : ℝ} (hv : ‖v.2.1.2.2‖*s.reserve ≤ Y) (hd : ‖D‖ ≤ Y) :
    ‖s.update j (h.maskRate j z v D)‖ ≤ chordGain m*Y := by
  let u : Input := (0,(0,0,v.2.1.2.2),0)
  have he : ‖u‖ = ‖v.2.1.2.2‖ := by
    simp [u, Prod.norm_def, max_eq_right (norm_nonneg _), max_eq_left (norm_nonneg _)]
  have he' : h.maskRate j z v D = h.maskRate j z u D := by rfl
  have hh := (norm_nonneg _).trans hd
  have hc := crudeGain_nonneg m
  have ht := s.grid.pos (j+1)
  rw [he']
  refine (update_norm s j _ (by positivity : 0 ≤ crudeGain m*s.grid.t (j+1)*Y)
    (h.crude_mask_bound hj z (show ‖u‖*s.reserve ≤ Y by rwa [he]) hd)).trans_eq ?_
  unfold priceAt chordGain
  field_simp
  ring

theorem chord_speed (hj : j ≤ s.grid.k) (v : Input) (z : ℕ → Ω) (D : Op) :
    ‖h.velocity v z D j‖ ≤ (1+chordGain m)^j * max (‖v.2.1.2.2‖*s.reserve) ‖D‖ := by
  let Y := max (‖v.2.1.2.2‖*s.reserve) ‖D‖
  have hy : 0 ≤ Y := (norm_nonneg _).trans (le_max_right _ _)
  have hm := chordGain_nonneg m
  induction j with
  | zero =>
    rw [pow_zero,one_mul,velocity]
    exact le_max_right _ _
  | succ j ih =>
    have hv : ‖v.2.1.2.2‖*s.reserve ≤ (1+chordGain m)^j * Y :=
      (le_max_left _ _).trans (le_mul_of_one_le_left hy
        (one_le_pow₀ (le_add_of_nonneg_right hm)))
    have hd := ih (Nat.le_of_succ_le hj)
    rw [velocity]
    refine (norm_add_le _ _).trans ((add_le_add hd (h.chord_mask hj z hv hd)).trans_eq ?_)
    rw [pow_succ']
    unfold Y
    ring

theorem chord_speed_extra (hj : j ≤ s.grid.k) (v : Input) (z : ℕ → Ω)
    (D : (ℕ → Ω) → Op) :
    ‖h.chordEarlier j v D z‖ ≤ 2*(1+chordGain m)^j * max (‖v.2.1.2.2‖*s.reserve) ‖D z‖ := by
  have ht := h.chord_speed hj v z (D z)
  have hm := chordGain_nonneg m
  have hy := (norm_nonneg (D z)).trans (le_max_right (‖v.2.1.2.2‖*s.reserve) _)
  have hh := (le_max_right _ _).trans (le_mul_of_one_le_left hy
    (one_le_pow₀ (n:=j) (le_add_of_nonneg_right hm)))
  rw [show h.chordEarlier j v D z = h.velocity v z (D z) j - D z by
    rw [h.chord_split j v D z,add_sub_cancel_left]]
  exact (norm_sub_le _ _).trans ((add_le_add ht hh).trans_eq (by ring))

end Critical.Shield.Method.Vary.Gauge.Room
end