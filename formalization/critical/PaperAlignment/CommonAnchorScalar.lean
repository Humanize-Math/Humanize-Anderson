import PaperAlignment.CommonAnchorClosed

/-! Two independent plans and screening methods at common input noise and parameters. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAnchorScalarUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {q' : Plan β} {m' : Method q'.setup}
variable {b : Course (Space Ω) m'} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open MatrixSmoothing
variable {σ A : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1}

open Shield.Spatial (measuredResponse)
namespace Reference

def Comparison (P : ProbabilityMeasure Ω) (y z : Contact (Space Ω) β)
    (t D η M : ℝ) : Prop :=
  ∀ (p : Reference y) (v : Reference z) (ε : ℝ), 0 ≤ ε →
    (∀ i j, |p.G i j - v.G i j| ≤ ε) →
    (∫ w, |p.scalar w - v.scalar w| ∂supply P) ≤
      commonError t (4/β) D η M + (2048/β^2)*ε ∧
    |p.scaledMass (supply P) - v.scaledMass (supply P)| ≤
      commonError t (4/β) D η M + (2048/β^2)*ε

theorem of_reading (P : ProbabilityMeasure Ω)
    (ha : y.a = z.a) (hy : Solution a i t y) (hz : Solution b j t z)
    (hh : ∀ (p : Reference y) (v : Reference z), p.heat = v.heat →
      (∫ w, |p.reading w - v.reading w| ∂supply P) ≤ D*(4/β)^2 + 2*Real.exp (-(η*M)/60)) :
    Comparison P y z t D η M := by
  intro p v ε hε he
  let p' : Reference z := p.move ha.symm
  have ht : y.S = Real.exp t^2 := by rw [←hy.time]; rfl
  have ht' : z.S = y.S := by
    rw [Contact.S,Contact.S,neg_injective (hz.time.trans hy.time.symm)]
  have hi := p.scalar_integrable (supply P)
  have hj := v.scalar_integrable (supply P)
  have hk := p'.scalar_integrable (supply P)
  have h₀ : (∫ w, |p.scalar w - p'.scalar w| ∂supply P) ≤ commonError t (4/β) D η M := by
    simp_rw [p.scalar_reading,p'.scalar_reading,ht',←mul_sub,abs_mul,abs_of_pos y.positive]
    rw [integral_const_mul,ht]
    exact mul_le_mul_of_nonneg_left (hh p p' rfl) (sq_nonneg _)
  have h₁ : Integrable (fun _ : Space Ω => (2048/β^2)*ε) (supply P) := integrable_const _
  have h₂ : (∫ w, |p.scalar w - v.scalar w| ∂supply P) ≤
      commonError t (4/β) D η M + (2048/β^2)*ε := by
    refine (integral_mono (hi.sub' hj).abs ((hi.sub' hk).abs.add'' h₁) (fun w => ?_)).trans ?_
    · exact (abs_sub_le _ (p'.scalar w) _).trans (add_le_add le_rfl (p'.scaled_change v
        hz.short hε he w))
    rw [integral_add (hi.sub' hk).abs h₁,integral_const,measureReal_univ_eq_one,one_smul]
    exact add_le_add h₀ le_rfl
  refine ⟨h₂,?_⟩
  rw [scaledMass,scaledMass,← integral_sub hi hj]
  exact abs_integral_le_integral_abs.trans h₂

end Reference

theorem across_anchor (P : ProbabilityMeasure Ω) (q q' : Plan β)
    (hη : β ≤ η) (hη' : η ≤ 1) :
    ∀ᶠ M in atTop, ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {m : Method q.setup} {m' : Method q'.setup} {a : Course (Space Ω) m} {b : Course (Space Ω) m'} {n n' i j D t}
      {y z : Contact (Space Ω) β},
      Schedule W a n M → Schedule W b n' M → Across a b D →
      Face a t i → Face b t j → Paid W a n i → Paid W b n' j →
      Solution a i t y → Solution b j t z → t ≤ -(η*M)/2 →
      (∀ p : Reference y, Chargeable (supply P) (measuredResponse p) a.τ (4/β) β M) →
      (∀ p : Reference z, Chargeable (supply P) (measuredResponse p) b.τ (4/β) β M) →
      Reference.Comparison P y z t D η M := by
  filter_upwards [across_budget P q q' (4/β) (q.beta.trans_le hη) hη',
    eventually_ge_atTop (0:ℝ)] with M h hm
  intro W m m' a b n n' i j D t y z sa sb he hi hj ha hb hy hz ht hu hv
  have ha' := hy.symbol.trans (he.symbol.trans hz.symbol.symm)
  have ht'' := neg_injective (hy.time.trans hz.time.symm)
  refine Reference.of_reading P ha' hy hz ?_
  intro p p' hp
  refine h sa sb he hi.bound hj.bound ha hb (hi.inside.1.trans ht) (hj.inside.1.trans ht)
    ((hu p).earlier hη hm) ((hv p').earlier hη hm) (p.response_bound hy) (p'.response_bound hz)
    ((p.reading_integrable P).sub' (p'.reading_integrable P))
    (p.compare p' hp ha' ht'' hy hz) ?_
  intro w
  rw [neg_sub]
  exact p'.compare p hp.symm ha'.symm ht''.symm hz hy w

end Critical.Shield.Reset
