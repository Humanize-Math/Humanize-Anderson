import Critical.AnnulusFrozenPassage

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenStateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 120000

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
namespace Room
open Shot Shot.Backheat Tangent Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {i l n f o a b : ℕ} {u σ H η : ℝ} {μ : Measure (ℕ → Ω)}
  {h : s.Room w} {E : Set (ℕ → Ω)} {T : (ℕ → Ω) → Op}
local notation "touching" => fun x => h.frozen_touch l x \ E
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)

variable {c : ℝ} {v : Input} {V : (ℕ → Ω) → ℕ → Op}
local notation "E₀" => Real.exp (c*A)*H

def FrozenCoarse (i l : ℕ) (μ : Measure (ℕ → Ω))
    (V : (ℕ → Ω) → ℕ → Op) (σ C : ℝ) :=
  ∀ r ∈ Finset.Icc i l, ∃ Y : (ℕ → Ω) → ℝ, Bound ν₀ 128 Y (C+C) ∧
    ∀ᵐ z ∂μ, σ*‖V z r‖ ≤ Y z

theorem frozen_state (hm : μ ≤ ν₀) (hl : l < s.grid.k) (hh : 0 ≤ H)
    (hp : FrozenCoarse (P:=P) i l μ V σ (E₀)) :
    ∃ Z : (ℕ → Ω) → ℝ, Measurable Z ∧ (∀ z, 0 ≤ Z z) ∧
      Bound ν₀ 128 Z (((s.grid.k:ℝ)+1)*((E₀)+(E₀))) ∧
      ∀ᵐ z ∂μ, ∀ r ∈ Finset.Icc i l, σ*‖V z r‖ ≤ Z z := by
  let t := Finset.Icc i l
  unfold FrozenCoarse at hp
  choose! Y hY hy using hp
  let Z (z : ℕ → Ω) := ∑ r ∈ t, ‖Y r z‖
  have hb : Bound ν₀ 128 Z (((s.grid.k:ℝ)+1)*((E₀)+(E₀))) := by
    have hu := Bound.uniform_sum (T:=fun r z => ‖Y r z‖) (by decide : (128:ℕ) ≠ 0) t
      (fun r hr => (hY r hr).norm)
    refine hu.mono (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have ht : t ⊆ Finset.range (s.grid.k+1) := fun r hr => Finset.mem_range.mpr
      (Nat.lt_succ.mpr ((Finset.mem_Icc.mp hr).2.trans hl.le))
    simpa using (Nat.cast_le (α:=ℝ)).mpr (Finset.card_le_card ht)
  let F z := ‖hb.measured.mk Z z‖
  have hM : Measurable F := hb.measured.stronglyMeasurable_mk.measurable.norm
  have ha := hb.measured.ae_eq_mk
  refine ⟨F,hM,fun _ => norm_nonneg _,hb.major hM.aestronglyMeasurable ?_,?_⟩
  · filter_upwards [ha] with z hz
    unfold F
    rw [←hz,Real.norm_of_nonneg (norm_nonneg _)]
  have he : ∀ᵐ z ∂μ, ∀ r ∈ t, σ*‖V z r‖ ≤ Y r z :=
    ae_all_iff.mpr fun r => ae_all_iff.mpr fun hr => hy r hr
  filter_upwards [he,ae_mono hm ha] with z hz hz'
  intro r hr
  unfold F
  rw [←hz']
  exact (hz _ hr).trans (((le_abs_self _).trans
    (Finset.single_le_sum (f:=fun r => ‖Y r z‖) (fun _ _ => norm_nonneg _) hr)).trans
    (le_abs_self _))

theorem frozen_operator (ha : s.Account (Real.exp (2*A))) (hs : 0 ≤ σ)
    (hi : i < s.grid.k) (z : ℕ → Ω) :
    σ*‖sandwich (h.frozenFace hi) z v.2.1 (V z i)‖ ≤ Real.exp (10*A)*
      (Real.exp (11*A)*(σ*‖kinetic v.2.1‖) + σ*‖V z i‖) := by
  let a := h.frozenFace hi
  have he : a.S = s.grid.t (i+1) := h.frozen_time hi
  have hu : a.S ≤ 1 := he.trans_le (s.grid.unit _ hi)
  have hb : Board.kineticCost s ≤ Real.exp (11*A) := by
    refine (le_add_of_nonneg_right (Real.exp_pos (10*A)).le).trans ?_
    simpa only [show (10:ℝ)+1=11 by norm_num] using Board.bill_price ha (le_refl 10)
  have hv := Reading.sandwich_budget a z hu
    (h.frozen_bounded hi.le (restore W z)) v.2.1 (V z i)
  rw [he] at hv
  refine (mul_le_mul_of_nonneg_left hv hs).trans ?_
  rw [mul_left_comm,mul_add,mul_left_comm σ]
  have hh := Board.kineticCost_nn s
  exact mul_le_mul (Board.sandwich_loss ha hi)
    (add_le_add (mul_le_mul_of_nonneg_right hb (by positivity)) le_rfl)
    (add_nonneg (mul_nonneg hh (by positivity)) (mul_nonneg hs (norm_nonneg _)))
    (Real.exp_pos _).le

end Room
end Gauge
end Critical.Shield.Method.Vary
