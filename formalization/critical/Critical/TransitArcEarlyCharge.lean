import Critical.ResetFlow

noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

variable {u : Space Ω → UnitTorusL2}

/-- An observation before the terminal radius earns the decay at that
observation. The matrix and the method keep their original parameter β. -/
theorem aggregate_before (P : ProbabilityMeasure Ω) (q : Plan β) (C : ℝ)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ M in atTop, ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {m : Method q.setup} {a : Course (Space Ω) m} {n i}
      (_ : Schedule W a n M) (_ : i ≤ a.r.k) (_ : Paid W a n i) (_ : a.r.logPoint i ≤ -(η*M)/2)
      {u : Space Ω → UnitTorusL2} {τ : ℝ}, τ ≤ 9*a.τ →
      Chargeable (supply P) u τ C η M →
      ∃ F : Space Ω → ℝ, Integrable F (supply P) ∧
        (∀ z, Energy a u i z - Energy a u 0 z ≤ F z) ∧
        (∫ z, F z ∂supply P) ≤ Real.exp (-(η*M)/60) := by
  filter_upwards [paid_rms (μ := supply P) hη,
    total_charge hη (q.setup.loss.K*q.setup.M) C,
    eventually_poly (show 0 < η/2 by have := hη; positivity) 0 48,
    eventually_gt_atTop (0:ℝ)] with M hR hC hA hM
  intro W m a n i s hi hp hstop u τ hτ hc
  suffices hh : ∃ F : Space Ω → ℝ, Integrable F (supply P) ∧
      (∀ z, Energy a u i z - Energy a u 0 z ≤ F z) ∧
      (∫ z, F z ∂supply P) ≤ i*q.setup.M*loss η M C by
    obtain ⟨F,hF,he,h⟩ := hh
    refine ⟨F,hF,he,h.trans (le_trans ?_ hC)⟩
    rw [mul_right_comm _ q.setup.M M]
    have hl : 0 ≤ loss η M C := by unfold loss; positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr hi).trans (a.r.count.trans
        (mul_le_mul_of_nonneg_left s.left q.setup.loss.pos.le))) q.setup.nonneg) hl
  induction i with
  | zero =>
    exact ⟨fun _ => 0,integrable_const _,fun z => by simp,by simp⟩
  | succ i ih =>
    obtain ⟨F,hF,he,h⟩ := ih (Nat.le_of_succ_le hi)
      (fun j hj => hp _ (hj.trans (Nat.lt_succ_self _)))
      ((a.r.logPoint_mono (Nat.le_succ i)).trans hstop)
    let t := a.r.t (i+1)
    have ht : 0 < t := a.r.pos _
    let Φ := Sync.heat ht s.pos
    let b := sheet W a n i
    have hb : (∫ z, weight (b.m z) ∂supply P) ≤ price t := hp i (Nat.lt_succ_self _)
    obtain ⟨_,hu⟩ := depth_range a.r s.bottom hi
    have hd' : η*M/2 ≤ depth t := by
      rw [Mesh.logPoint,min_eq_left hi] at hstop
      unfold depth t
      linarith only [hstop]
    have hu' : depth t ≤ 3*M := hu.trans (mul_le_mul_of_nonneg_left s.left (by norm_num))
    have fee : ∃ G : Space Ω → ℝ, Integrable G (supply P) ∧ (∀ z,
        (⟪Φ (u z),Screen.multiplication (b.m z) (Φ (u z))⟫_ℂ).re ≤ G z) ∧
        (∫ z, G z ∂supply P) ≤
          2*threshold t*price t + 2*(power η M/threshold t^7) + C^2*miss M := by
      rcases hc with h₁|⟨h₁,h₂⟩
      · let cut := Screen.CutHeat.of_radius (div_pos ht (sq_pos_of_pos s.pos))
          (show 0 < Real.sqrt t/20 by positivity) (χ_measurable t) (χ_range t) (χ_inner ht)
        exact h₁.cell b cut hb (Real.exp_pos _) (Real.exp_pos _).le
      have hh : 24*Real.sqrt t ≤ 1/2 := by
        have hx := Real.exp_le_exp.mpr (show η/2*M ≤ depth t by linarith only [hd'])
        rw [depth,Real.exp_neg,Real.exp_log (Real.sqrt_pos.mpr ht)] at hx
        rw [pow_zero,mul_one] at hA
        have hv := (le_inv_comm₀ (by norm_num : (0:ℝ)<48) (Real.sqrt_pos.mpr ht)).mp
          (hA.trans hx)
        linarith only [hv]
      exact hR ht s.pos (div_le_one_of_le₀ ((a.r.unit _ hi).trans
        (one_le_pow₀ s.one)) (sq_nonneg _)) s.short hd' u C h₁
        (h₂ t ht (hτ.trans (mul_le_mul_of_nonneg_left (a.r.first _ hi) (by norm_num))) hh) b hb
    obtain ⟨G,hG,hg,h'⟩ := fee
    have hp' : 0 ≤ q.setup.M/t := div_nonneg q.setup.nonneg ht.le
    refine ⟨fun z => F z + (q.setup.M/t)*G z,hF.add (hG.const_mul _),?_,?_⟩
    · intro z
      rw [s.increment,add_sub_right_comm]
      exact add_le_add (he z) (mul_le_mul_of_nonneg_left (hg z) hp')
    rw [integral_add hF (hG.const_mul _),integral_const_mul]
    refine (add_le_add h (mul_le_mul_of_nonneg_left
      (h'.trans (price_bound ht hη hη' hM hd' hu' C)) hp')).trans_eq ?_
    push_cast
    field_simp
    ring

end Critical.Shield.Reset
