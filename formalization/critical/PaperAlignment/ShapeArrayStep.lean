import Critical.JointPairs

/-! Convert a held comparison at one scale, without the requirement that the
second array come from the same terminal chart as the first. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
local instance arrayPairInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

private theorem array_increase {x y A B : ℝ} (h : Secant.Chain x y 0 A A) (hl : A ≤ B) :
    Secant.Chain x y 0 B B := by
  obtain ⟨k,z,f,θ,e,hx,hy,ht,he,hp⟩ := h
  refine ⟨k,z,f,θ,e,hx,hy,ht,he.trans hl,?_⟩
  intro i hi
  obtain ⟨hθ,hf,hj⟩ := hp i hi
  obtain ⟨D,hd,hm⟩ := hf.diff
  refine ⟨hθ,⟨hf.cont,hf.lip,D,hd,?_⟩,hj⟩
  filter_upwards [hm] with t ht
  exact fun hi => (ht hi).trans (mul_le_mul_of_nonneg_left hl hθ)

private def ArrayConverts (K N σ e : ℝ) : Prop :=
  ∀ x y : ℝ, Secant.Held x y K N σ → ∀ u : ℝ, e/8 ≤ u → Secant.Chain x y 0 u u

private theorem arrays_eventually {K σ c : ℝ} (hK : 1 ≤ K) (hσ : 0 < σ) (hc : c ≤ σ) :
    ∀ᶠ j in atTop, ArrayConverts K (scale j) σ (Real.exp (-2*c*scale j)) := by
  have hh := (scale_exp_tendsto (show 0 < 2*σ by positivity)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num))
  filter_upwards [hh,Secant.held_eventually (F := ℝ) hK hσ] with j hj ht
  intro x y he u hu
  apply array_increase (ht _ _ he)
  refine le_trans ?_ hu
  calc
    _ = Real.exp (-(2*σ)*scale j) * Real.exp (-(2*σ)*scale j) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ 1/8 * Real.exp (-2*c*scale j) := by
      refine mul_le_mul hj.le (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by norm_num)
      exact mul_le_mul_of_nonneg_right (by linarith only [hc]) (scale_pos j).le
    _ = _ := by ring

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (b : PairDirections)

variable {q φ W u b}

private theorem HeldCross.array_cross {p z : ℕ → Record.Box} {k l : ℕ} {α K N σ e v : ℝ}
    (h : q.HeldCross b p z k l α K N σ) (hc : ArrayConverts K N σ e) (hv : e/8 ≤ v/4) :
    q.Cross b p z k l α v := by
  obtain ⟨hs,hx,hy⟩ := h
  exact ⟨hs,hc _ _ hx _ hv,hc _ _ hy _ hv⟩

private theorem HeldPairStep.array_step {p z : ℕ → Record.Box} {j : ℕ} {A δ ρ κ c σ : ℝ}
    (h : q.HeldPairStep φ W b p z j A δ ρ κ c σ)
    (hc : ArrayConverts A (scale j) σ (Real.exp (-2*c*scale j))) :
    q.PairStep φ W b p z j A δ ρ κ c := by
  obtain ⟨hr,hu,hl⟩ := h
  refine ⟨hr,fun hh => ?_,fun hh => ?_⟩
  · obtain ⟨hm,hx,hy⟩ := hu hh
    have hv : Real.exp (-2*c*scale j)/8 ≤ Real.exp (-2*c*scale j)/4 := by
      linarith only [Real.exp_pos (-2*c*scale j)]
    exact ⟨hm,hx.array_cross hc hv,hy.array_cross hc hv⟩
  · obtain ⟨hm,hmesh,hd⟩ := hl hh
    exact ⟨hm,hmesh,hd.array_cross hc (by exact le_of_eq (by ring))⟩


theorem array_steps {A σ c : ℝ} (ha : 1 ≤ A) (hs : 0 < σ) (hc : c ≤ σ) :
    ∀ᶠ j in atTop, ∀ {p z : ℕ → Record.Box} {δ ρ κ : ℝ},
      q.HeldPairStep φ W b p z j A δ ρ κ c σ → q.PairStep φ W b p z j A δ ρ κ c := by
  filter_upwards [arrays_eventually ha hs hc] with j hj p z δ ρ κ h
  exact h.array_step hj

end Critical.Trajectory.Chart
