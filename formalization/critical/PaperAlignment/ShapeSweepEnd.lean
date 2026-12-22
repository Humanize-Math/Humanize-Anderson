import PaperAlignment.ShapeSweepPhysical

/-! No asymptotic formula for the shape correction is used here.
Uniform bounds on the speeds and the smoothed tests suffice. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology Set VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000


namespace Sweep
variable {X : Type*} [MetricSpace X]
  {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}

theorem Experiment.end_state {p : Experiment X} {x : X} {C e : ℝ} {r : ℕ}
    (ht : p.time x = 0) (hg : (p.f x).G = 1)
    (hr : 0 < r) (ha : p.advance φ ψ W x C e r) (u : ℝ) :
    ∃ (y : Frame) (c : ℝ),
      y.i.ε = (p.f x).i.ε ∧ matrixCube y.G (C/y.i.length) ∧
      |error 0 y.i y.G| ≤ C + |Cutoff.error u (p.f x).i| + |u| ∧
      Paper.BL.ld (physicalLaw φ W (p.f x).i (p.mass x))
        (y.law ψ W c) ≤ r*(3*e) := by
  obtain ⟨y,hy,⟨he,hc,hG⟩,hd⟩ := p.finish φ ψ W ht hr ha
  have he' : (p.f y).i.length = (p.f x).i.length := by rw [Cutoff.length,he,Cutoff.length]
  refine ⟨p.f y,p.mass y,he,?_,?_,?_⟩
  · intro i j
    rw [he']
    simpa only [hg,mul_one] using hG i j
  · rw [hg,clock,clock,Matrix.det_one,Real.sqrt_one,mul_one,mul_one] at hc
    rw [error,clock,he']
    unfold Cutoff.error
    exact (abs_sub_le _ (p.f x).i.y _).trans (by
      have hh := abs_sub_le (p.f x).i.y ((p.f x).i.length+21/32*Real.log (p.f x).i.length+u)
        ((p.f x).i.length+21/32*Real.log (p.f x).i.length+0)
      rw [add_zero,add_sub_cancel_left] at hh
      rw [add_zero,add_assoc]
      exact add_le_add hc hh)
  · simpa only [law,ht,hy,show mix φ ψ 0 = φ by simp [mix],
      show mix φ ψ 1 = ψ by simp [mix],Frame.at_one _ φ W hg] using hd

def localComparison (X : Type*) [MetricSpace X] (φ ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ) : Prop :=
  ∀ m : ℝ, ∃ (p : ℕ → Experiment X) (x : ℕ → X) (r : ℕ → ℕ) (e : ℕ → ℝ) (C : ℝ),
    Tendsto (fun n => ((p n).f (x n)).i) atTop (Cutoff.approach u) ∧
    Tendsto (fun n => (r n:ℝ)*(3*e n)) atTop (𝓝 0) ∧
    ∀ n, (p n).time (x n) = 0 ∧ ((p n).f (x n)).G = 1 ∧
      (p n).mass (x n) = atMass φ W ((p n).f (x n)).i m ∧ 0 < r n ∧
      (p n).advance φ ψ W (x n) C (e n) (r n)

theorem localComparison.bounded {u : ℝ} (h : localComparison X φ ψ W u) :
    BoundedComparison φ ψ W u := by
  intro m
  obtain ⟨p,x,r,e,C,hi,he,ha⟩ := h m
  choose y c hε hG hb hd using fun n =>
    Experiment.end_state (ha n).1 (ha n).2.1 (ha n).2.2.2.1 (ha n).2.2.2.2 u
  obtain ⟨ht,hu⟩ := Cutoff.tendsto_iff.mp hi
  refine ⟨_,y,c,hi,⟨ht.congr' (.of_forall fun n => (hε n).symm),⟨C,.of_forall hG⟩,
    ⟨C+1+|u|,?_⟩⟩,?_⟩
  · filter_upwards [hu.abs.eventually (ge_mem_nhds (by norm_num : |(0:ℝ)| < 1))] with n hn
    exact (hb n).trans (by gcongr)
  refine squeeze_zero (fun n => Paper.BL.nonneg _ _) ?_ he
  intro n
  have hn := hd n
  rw [(ha n).2.2.1] at hn
  exact hn

end Sweep
end Critical.Shape
