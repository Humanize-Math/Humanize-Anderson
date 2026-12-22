import PaperAlignment.EarlierInput

/-! A heat preimage on each supported vector, stable under comparing two configurations. -/


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Board
open Shot Shot.Thermal Shot.Backheat



local notation "H" => UnitTorusL2
variable {r R κ D M E t : ℝ} {x : UnitTorus} {ht : 0 < t} {f g : H}


local notation "Op" => UnitTorusOperator
variable {A L : ℝ} {S T : Op}

structure PatchLeg (ht : 0 < t) (x : UnitTorus) (r A L : ℝ) (T : Op) : Prop where
  bound : ‖T‖ ≤ L
  preimage : ∀ l : ℝ, 1 ≤ l → l ≤ A^2 → ∀ u : UnitTorusDomain,
    Screen.Supported u (testing (l*r) x) →
    Tight ht x (2*(l*r)) (L*‖(u:H)‖) (2*leak ⌊A⌋₊*L*‖(u:H)‖) (T (u:H))

theorem PatchLeg.sub (h : PatchLeg ht x r A L T) (h' : PatchLeg ht x r A L S) :
    PatchLeg ht x r A (2*L) (T-S) := by
  refine ⟨(norm_sub_le _ _).trans ((add_le_add h.bound h'.bound).trans_eq (by ring)),?_⟩
  intro l hl hh u hu
  obtain ⟨v,hv,hv',hv''⟩ := h.preimage l hl hh u hu
  obtain ⟨w,hw,hw',hw''⟩ := h'.preimage l hl hh u hu
  refine ⟨v-w,?_,(norm_sub_le _ _).trans ((add_le_add hv' hw').trans_eq (by ring)),?_⟩
  · filter_upwards [hv,hw,Lp.coeFn_sub v w] with y hy hz he
    intro hi
    rw [he,Pi.sub_apply,hy hi,hz hi,sub_zero]
  rw [ContinuousLinearMap.sub_apply,map_sub,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add hv'' hw'').trans_eq (by ring))

end Gauge.Board
namespace Gauge.Room
open Shot Shot.Backheat

local notation "H" => UnitTorusL2
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {i j : ℕ} (h : s.Room w)
  {x : UnitTorus} {z : ℕ → Ω} {r τ L : ℝ}

include h in
theorem patch_op_bound (hi : i ≤ j) (z : ℕ → Ω) :
    ‖s.potentialAt j w z - s.potentialAt i w z‖ ≤ Shot.price s i j := by
  induction hi with
  | refl => simp [Shot.price]
  | @step l hle ih =>
    have hk : ‖s.update l (h.mask l z)‖ ≤ priceAt s l := by
      refine (update_norm s l (h.mask l z) zero_le_one ?_).trans_eq (mul_one _)
      intro y
      have hy : h.mask l z y ∈ Set.Icc (0:ℝ) 1 := ψ_range _
      rw [abs_of_nonneg hy.1]
      exact hy.2
    rw [h.evolve,add_sub_right_comm,Shot.price,Finset.sum_Ico_succ_top hle]
    exact (norm_add_le _ _).trans (add_le_add ih hk)

theorem exact_patch (hτ : 0 < τ) (hi : i ≤ j) (hj : j ≤ s.grid.k)
    (hr : Real.sqrt (s.grid.t j) ≤ r)
    (hv : h.Vacant z x (A^2*r) (2*τ) i j) (hp : Shot.price s i j ≤ L) :
    Board.PatchLeg hτ x r A L (s.potentialAt j w z - s.potentialAt i w z) := by
  refine ⟨(h.patch_op_bound hi z).trans hp,?_⟩
  intro l hl hh u hu
  have h₀ : 0 ≤ r := (Real.sqrt_nonneg _).trans hr
  have h₁ : h.Vacant z x (l*r) (2*τ) i j :=
    fun k hk ht y hy => hv k hk ht y (hy.trans (add_le_add (mul_le_mul_of_nonneg_right hh h₀) le_rfl))
  have h₂ : ‖(u:H)-(u:H)‖ ≤ 0 := by simp
  have h₃ := h.patch_preimage hτ hi h₁ hu le_rfl h₂ (hr.trans
    (le_mul_of_one_le_left h₀ hl)) hj
  rw [add_zero,zero_add] at h₃
  obtain ⟨v,hv,hv',hv''⟩ := h₃
  have he : 0 ≤ leak ⌊A⌋₊ := by unfold leak; positivity
  exact ⟨v,hv,hv'.trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _)),
    hv''.trans ((mul_le_mul_of_nonneg_right hp (by positivity)).trans_eq (by ring))⟩

#print axioms exact_patch
end Gauge.Room
end Critical.Shield.Method.Vary