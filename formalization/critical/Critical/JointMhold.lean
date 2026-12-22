import Critical.JointBudget
import Critical.JointCross

/-! The two unscaled transports can be checked using the tangent
estimate on each subinterval. Only the original moment estimates enter
the mass comparison at both dyadic radii. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 95000

theorem Secant.held_of_motion {x y K N κ : ℝ} (k : ℕ) (z : ℕ → ℝ)
    (f : ℕ → ℝ → ℝ) (θ : ℕ → ℝ)
    (hx : z 0 = x) (hy : z k = y) (hk : (k : ℝ) ≤ K*N^5)
    (ht : (∑ i ∈ Finset.range k, θ i) ≤ 4*N)
    (hm : ∀ i < k, 0 ≤ θ i ∧ Secant.Motion (f i) (θ i * (K * Real.exp (-(8*κ)*N))) ∧
      |z (i+1) - f i 1| + |f i 0 - z i| ≤ Real.exp (-(8*κ)*N)) :
    Secant.Held x y K N κ := by
  refine ⟨k,z,f,θ,hx,hy,hk,ht,?_⟩
  intro i hi
  obtain ⟨h₁,h₂,h₃⟩ := hm i hi
  exact ⟨h₁,h₂.piece,by simpa only [Real.norm_eq_abs] using h₃⟩

namespace Trajectory.Chart
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s) (align : ℕ → Record.Box → Record.Box → ℝ)

def MomentCross (p z : ℕ → Record.Box) (k l : ℕ) (α A N σ b a : ℝ) : Prop :=
  let r := q.point k (z k)
  let F := q.physicalMean φ W d B s m mesh l r.i r.G
  let x := align k (p k) (z k)
  (∀ (hr : Nonempty (Seed.Mesh s.setup (scale l) (Seed.micro (q.L+1) B r.i)))
      (hn : 0 < (⌊r.i.length⌋₊:ℝ))
      (h : Response (q.lineOperator φ W d B s m mesh r l hr hn)),
    q.MassMoments φ W d B s m mesh r l hr hn h x α N b a) ∧
  Secant.Held (F x) (q.unscaled d l (p l)) A N (2*σ) ∧
  Secant.Held (F r.c) (q.unscaled d l (z l)) A N (2*σ)

theorem mhold_of_moments {A b : ℝ} (hA : 1 ≤ A) (hb : 0 < b) (ρ σ a : ℝ) :
    ∀ᶠ j in atTop, ∀ (p z : ℕ → Record.Box) (k l : ℕ), l ≤ k → k ≤ j+1 →
      |align k (p k) (z k)| ≤ q.L * Real.exp (2*scale k) →
      let α := A/4 * scale j ^ (-ρ)
      q.MomentCross φ W d B s m mesh align p z k l α A (scale j) σ b a →
      q.Mhold φ W d B s m mesh align p z k l α A (scale j) σ := by
  filter_upwards [scale_tendsto.eventually
    (mask_payment (2*s.setup.loss.K) s.setup.M a ρ hb)] with j hj
  intro p z k l hl hk hx α h
  obtain ⟨hm,h₁,h₂⟩ := h
  refine ⟨?_,h₁,h₂⟩
  intro hr hn h
  apply q.mark_of_moments φ W d B s m mesh (q.point k (z k)) l hr hn h hx
    (scale_pos j) _ (hm hr hn h)
  have hw : 1 ≤ (scale k/(d.s.β*scale l))^(1/4:ℝ) := by
    apply Real.one_le_rpow _ (by norm_num)
    rw [le_div_iff₀ (mul_pos s.beta (scale_pos l)),one_mul]
    exact (mul_le_of_le_one_left (scale_pos l).le s.short).trans (scale_mono hl)
  have hp := scale_pos j
  have hM := s.setup.nonneg
  have hK : 0 ≤ s.setup.loss.K :=
    nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (mesh l (q.point k (z k)).i hr).count)
      (scale_pos l)
  have he : s.setup.loss.K*scale l ≤ 2*s.setup.loss.K*scale j := by
    have ht := mul_le_mul_of_nonneg_left (scale_mono (hl.trans hk)) hK
    rw [scale_succ] at ht
    exact ht.trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans (hj.trans ?_)
  have hα : scale j^(-ρ)/4 ≤ α := by
    unfold α
    linarith only [mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hp.le (-ρ))]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (hα.trans (le_mul_of_one_le_right ((by positivity : 0 ≤ scale j^(-ρ)/4).trans hα) hw))
    (by norm_num : (0:ℝ) ≤ 2))
  ring

end Trajectory.Chart
end Critical
