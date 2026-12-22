import Critical.OriginEnvelope
import Critical.OriginLineCost

/-! Uniform spectral domination at both cutoffs and for the
difference quotient. Only a fixed neighborhood of zero is needed. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 290000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {i j : Cutoff}
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

variable {Q : KineticMatrix} {τ g q : ℝ}
open Ward
open Wick


namespace Wick
local notation "Freq" => (Fin 4 → ℤ)
variable {Y : Type*} {s : Finset Y} {h L M D : ℝ} {w : Freq → ℝ}


theorem envelope_exists (m : UnitTorusMollifier) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ L : ℝ in atTop, ∀ {i j : Cutoff} {h : ℝ},
      h ∈ Set.Icc (-1:ℝ) 1 → i.ε = L⁻¹ * Real.exp (-h) → j.ε = L⁻¹ →
      ∃ w, Envelope m i j h M w ∧ (∑' k, w k) ≤ L^4*M := by
  obtain ⟨a,b,K,hk,he⟩ := signed m
  obtain ⟨X,hX,hx⟩ := line_cost m
  obtain ⟨Y,hY,hy⟩ := line_cost a
  obtain ⟨Z,hZ,hz⟩ := line_cost b
  let M := 1+4*K+X+K*(2*X+Y+Z)
  have hc : 0 < K*(2*X+Y+Z) := by positivity
  have hm : 1 ≤ M := by unfold M;linarith only [hk,hX,hc]
  refine ⟨M,hm,?_⟩
  filter_upwards [hx,hy,hz] with L h₁ h₂ h₃
  intro i j h hh hi hj
  let u (k : Freq) := lineBound m L⁻¹ k
  let v (k : Freq) := K*(2*u k + lineBound a L⁻¹ k + lineBound b L⁻¹ k)
  have hv : HasSum v (K*(2*(∑' k,u k)+(∑' k,lineBound a L⁻¹ k)+(∑' k,lineBound b L⁻¹ k))) :=
    (((h₁.1.hasSum.mul_left 2).add h₂.1.hasSum).add h₃.1.hasSum).mul_left K
  have hw := h₁.1.hasSum.add hv
  have hd (k : Freq) (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
      |change m (L⁻¹ * Real.exp (-t)) k| ≤ v k :=
    (change_bound m hk he _ _).trans (mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left (line_bound m _ k ht) (by norm_num))
        (line_bound a _ k ht)) (line_bound b _ k ht)) hk.le)
  have h₀ : (0:ℝ) ∈ Set.Icc (-1:ℝ) 1 := ⟨by norm_num,zero_le_one⟩
  have hb (k : Freq) : covariance m L⁻¹ k ≤ u k := by
    simpa only [neg_zero,Real.exp_zero,mul_one] using line_bound m L⁻¹ k h₀
  refine ⟨fun k => u k + v k,⟨hw.summable,hm,?_,?_,?_,?_⟩,?_⟩
  · intro k
    rw [hi]
    exact (line_bound m _ k hh).trans (le_add_of_nonneg_right ((abs_nonneg _).trans (hd k 0 h₀)))
  · intro k
    rw [hj]
    exact (hb k).trans (le_add_of_nonneg_right ((abs_nonneg _).trans (hd k 0 h₀)))
  · intro k
    rw [hi,hj]
    exact (line_step m k hh (hd k)).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left ((covariance_nn _ _ _).trans (hb k))) (abs_nonneg _))
  · intro k
    rw [hi,hj]
    refine line_step m k hh ?_
    intro t _
    refine (change_bound m hk he _ _).trans ?_
    have hl (z : UnitTorusMollifier) : covariance z (L⁻¹ * Real.exp (-t)) k ≤ 1 :=
      (spectrum_range _ _).2
    exact (mul_le_mul_of_nonneg_left (show 2*covariance m (L⁻¹ * Real.exp (-t)) k +
      covariance a (L⁻¹ * Real.exp (-t)) k + covariance b (L⁻¹ * Real.exp (-t)) k ≤ 4 by
      linarith only [hl m,hl a,hl b]) hk.le).trans (by unfold M;linarith only [hX,hc])
  rw [hw.tsum_eq]
  have hx' := add_le_add h₁.2 (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left h₁.2 (by norm_num : (0:ℝ) ≤ 2)) h₂.2) h₃.2) hk.le)
  apply hx'.trans
  unfold M
  linarith only [show 0 ≤ L^4*(1+4*K) by positivity]

end Wick

end Critical.Trajectory.FirstContact.Outer
