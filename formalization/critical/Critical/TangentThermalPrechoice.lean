import Critical.TangentThermalPreold
import Critical.TransitCloudOpen

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thermalPrechoiceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge
namespace Room
open Shot Shot.Backheat



local instance thermalPrechoiceMeas : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance thermalPrechoiceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}

theorem vacant_meas (h : s.Room w) (x : UnitTorus) (R τ : ℝ) (i j : ℕ) :
    MeasurableSet {z | h.Vacant z x R τ i j} := by
  let S := {F : ℕ → C(UnitTorus,ℝ) | ∀ l ∈ Finset.Ico i j,
    s.grid.t (l+1)/(⌊A⌋₊:ℝ)^2 < τ →
    ∀ y, dist y x ≤ R+Real.sqrt (s.grid.t (l+1))/10 → F l y = 0}
  have hs : IsClosed S := by
    unfold S
    simp only [Set.setOf_forall]
    repeat' refine isClosed_iInter (fun _ => ?_)
    exact isClosed_eq ((continuous_eval_const _).comp (continuous_apply _)) continuous_const
  have he : Measurable (fun z l => h.mask l z) := measurable_pi_lambda _ fun l =>
    (m.measurable W s.grid h.symbol ⌊A⌋₊ l (h.stage l)).comp (restore_measurable W)
  exact hs.measurableSet.preimage he

theorem choose_earlier (h : s.Room w) {l k n f : ℕ} (hl : l < s.grid.k) (hk : l ≤ k)
    {r : ℝ} (hr : r ≤ Real.sqrt (s.grid.t (l+1))) (p : UnitTorus × UnitTorus)
    (I : Fin (2*n+1) → ℕ) (T : Fin (2*n+1) → ℝ)
    (ht : ∀ i, 0 < T i)
    (hs : ∀ i j, i < j → A^2*T j ≤ T i)
    (hc : ∀ i, s.grid.t (l+1) ≤ A^f*T i)
    (hd : ∀ i g, I i ≤ g → g < l → T i ≤ s.grid.t (g+1))
    {z : ℕ → Ω} (hz : Cloud.CompactPast s.grid (fun r => h.mask r z) k n f A) :
    ∃ i, ∀ x : UnitTorus, x = p.1 ∨ x = p.2 →
      h.Vacant z x (A^2*r) (2*(T i/16)) (I i) l := by
  classical
  obtain ⟨t,htt,h₁'⟩ := hz l hk hl p.1
  obtain ⟨u,hu,h₂'⟩ := hz l hk hl p.2
  have hu' : (t ∪ u).card ≤ 2*n := (Finset.card_union_le _ _).trans (by omega)
  by_contra! hfail
  unfold Vacant at hfail
  push_neg at hfail
  choose x hx g hg hg' y hy hy' using hfail
  have hh (i) : g i ∈ t ∪ u := by
    obtain ⟨hi,hj⟩ := Finset.mem_Ico.mp (hg i)
    have h₁ := (hc i).trans (mul_le_mul_of_nonneg_left (hd i (g i) hi hj)
      (pow_nonneg s.pos.le _))
    have h₂ : dist (y i) (x i) ≤ (A^2+1)*Real.sqrt (s.grid.t (l+1)) := by
      rw [add_mul,one_mul]
      exact (hy i).trans (add_le_add (mul_le_mul_of_nonneg_left hr (sq_nonneg _))
        ((div_le_self (Real.sqrt_nonneg _) (by norm_num : (1:ℝ) ≤ 10)).trans
          (Real.sqrt_le_sqrt (s.grid.increasing (Nat.succ_le_succ hj.le) hl))))
    rw [Finset.mem_union]
    rcases hx i with he|he
    · rw [he] at h₂
      exact Or.inl (h₁' _ hj h₁ _ h₂ (hy' i))
    · rw [he] at h₂
      exact Or.inr (h₂' _ hj h₁ _ h₂ (hy' i))
  have hh' (i) : s.grid.t (g i+1) < A^2*(2*(T i/16)) := by
    refine ((div_lt_iff₀' (sq_pos_of_pos s.rolling_good.2.1.1)).mp (hg' i)).trans_le ?_
    have := ht i
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.floor_le s.pos.le) _) (by positivity)
  have he {i j} (hij : i < j) : g i ≠ g j := by
    intro heq
    have hu := hd i (g i) (Finset.mem_Ico.mp (hg i)).1 (Finset.mem_Ico.mp (hg i)).2
    rw [heq] at hu
    linarith only [hu,hh' j,hs i j hij,ht i]
  let e (i) : ↥(t ∪ u) := ⟨g i,hh i⟩
  have he' : Function.Injective e := by
    intro i j hij
    have hh : g i = g j := congrArg Subtype.val hij
    exact le_antisymm (le_of_not_gt (fun hm => he hm hh.symm))
      (le_of_not_gt fun hm => he hm hh)
  have hx' := Fintype.card_le_of_injective e he'
  rw [Fintype.card_fin,Fintype.card_coe] at hx'
  omega

end Room
end Gauge
end Critical.Shield.Method.Vary
