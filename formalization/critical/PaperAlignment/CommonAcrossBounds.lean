import PaperAlignment.CommonAcross

/-! Two independent plans and screening methods at common input noise and parameters. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAcrossBoundsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable (hσ hu) in
theorem Across.kernel_mean (h : Across a b D)
    (sa : Schedule W a n M) (sb : Schedule W b n' M)
    (hy : Solution a i t y) (hz : Solution b j t z)
    (p : UnitTorus × UnitTorus) :
    (∫ w, ‖paperHeatEntry y hσ hu w p - paperHeatEntry z hσ hu w p‖ ∂supply P) ≤
      Real.exp t^2*D*(heatConstant σ/β)^2 +
      sb.insertionMean y z hσ hu p j + sa.insertionMean y z hσ hu p i := by
  have ha := hy.symbol.trans (h.symbol.trans hz.symbol.symm)
  have ht := neg_injective (hy.time.trans hz.time.symm)
  have hs : y.S = z.S := by rw [Contact.S,Contact.S,ht]
  have hl : leg y.a hσ hu y.positive = leg z.a hσ hu z.positive := by
    have h' (x x' : ℝ) (hx : 0 < x) (hx' : 0 < x') (he : x = x') :
        leg y.a hσ hu hx = leg z.a hσ hu hx' := by subst x'; rw [ha]
    exact h' _ _ _ _ hs
  let f := leg y.a hσ hu y.positive
  have hf : ∀ x, ‖f x‖ ≤ heatConstant σ/y.S^2 :=
    leg_bound y.a hσ hu y.positive hy.short
  have h₁ := (legEntry_integrable y f p P).sub' (legEntry_integrable z f p P)
  have h₂ : Integrable (fun w => ∑ k ∈ Finset.range j, ‖sb.legInsertion y z f w p k‖)
      (supply P) := integrable_finset_sum _ (fun k _ => sb.leg_insert_integrable ht hf p k)
  have h₃ : Integrable (fun w => ∑ k ∈ Finset.range i, ‖sa.legInsertion y z f w p k‖)
      (supply P) := integrable_finset_sum _ (fun k _ => sa.leg_insert_integrable ht hf p k)
  let R := y.S*D*(heatConstant σ/β)^2
  have hi : Integrable (fun w => R + ∑ k ∈ Finset.range j, ‖sb.legInsertion y z f w p k‖)
      (supply P) := (integrable_const R).add h₂
  rw [paperHeatEntry,paperHeatEntry,←hl]
  refine (integral_mono h₁.norm (hi.add h₃) (fun w =>
    h.kernel_bound sa sb hy hz w p hf)).trans_eq ?_
  simp only [Pi.add_apply,integral_add hi h₃,integral_add (integrable_const R) h₂,
    integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  have he : Real.exp t^2 = y.S := by rw [←hy.time]; rfl
  rw [he]
  rfl

def ComparisonAcross (P : ProbabilityMeasure Ω) (q q' : Plan β)
    {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1) (η M : ℝ) : Prop :=
  ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {m : Method q.setup} {m' : Method q'.setup} {a : Course (Space Ω) m} {b : Course (Space Ω) m'}
    {y z : Contact (Space Ω) β} {i j : ℕ} {n n' t D : ℝ},
    PricedEntry W a i n M t y hσ hu → PricedEntry W b j n' M t z hσ hu →
    Across a b D → t ≤ -(η*M)/2 →
    ∀ p : UnitTorus × UnitTorus,
      (∫ w, ‖paperHeatEntry y hσ hu w p - paperHeatEntry z hσ hu w p‖ ∂supply P) ≤
        Real.exp t^2*(D*(heatConstant σ/β)^2 + 2*Real.exp (-(η*M)/20))

theorem across_entry_comparison (P : ProbabilityMeasure Ω) (q q' : Plan β)
    (hσ : 0 < σ) (hu : σ ≤ 1) (hη : β ≤ η) (hη' : η ≤ 1) :
    ∀ᶠ M in atTop, ComparisonAcross P q q' hσ hu η M := by
  obtain ⟨γ,hγ,he⟩ := Shield.Spatial.envelope_bound hσ hu P q.beta (hη.trans hη')
  obtain ⟨D,hD,hm⟩ := shade_volume hγ
  have hp := q.beta.trans_le hη
  filter_upwards [he,layer_total q σ hD hp,layer_total q' σ hD hp,Shield.Spatial.face_large hp,
    eventually_poly (by positivity : 0 < η/2) 0 48,eventually_ge_atTop (0:ℝ)]
    with M he hc hc' hv hr hM
  intro W m m' a b y z i j n n' t K hy hz h ht p
  have hw := Real.exp_pos t
  have hs : Real.exp t ≤ Real.exp (-η*(M/2)) := Real.exp_le_exp.mpr (by linarith only [ht])
  have hs' := hv.shrink hw (hs.trans (le_mul_of_one_le_left (Real.exp_pos _).le
    (by norm_num : (1:ℝ) ≤ 2)))
  have hr' : 24*Real.exp t ≤ 1/2 := by
    rw [pow_zero,mul_one] at hr
    have hh := hr.trans (Real.exp_le_exp.mpr (show η/2*M ≤ -t by linarith only [ht]))
    rw [Real.exp_neg] at hh
    have hf := (le_inv_comm₀ (by norm_num : (0:ℝ)<48) hw).mp hh
    linarith only [hf]
  have ha := hy.solution.symbol.trans (h.symbol.trans hz.solution.symbol.symm)
  have heq := neg_injective (hy.solution.time.trans hz.solution.time.symm)
  have hS : y.S = Real.exp t^2 := by rw [←hy.solution.time]; rfl
  have h₁ := hy.schedule.sum_insertions hy.face hy.points hy.ready hz.ready ha heq hS
    (show FiniteRows P y hσ hu a.τ M from hy.rms) (show FiniteRows P z hσ hu b.τ M from hz.rms)
    (le_mul_of_one_le_left ((Real.exp_pos _).le.trans hy.schedule.bottom) (by norm_num))
    h.right hM hη hη' ht hs' hr' hγ hD (fun x => hm hw x) he p
  have h₂ := hz.schedule.sum_insertions hz.face hz.points hy.ready hz.ready ha heq hS
    (show FiniteRows P y hσ hu a.τ M from hy.rms) (show FiniteRows P z hσ hu b.τ M from hz.rms)
    h.left (le_mul_of_one_le_left ((Real.exp_pos _).le.trans hz.schedule.bottom) (by norm_num))
    hM hη hη' ht hs' hr' hγ hD (fun x => hm hw x) he p
  have h₃ := hc y.positive.le ((Nat.cast_le.mpr hy.face.bound).trans
    (a.r.count.trans (mul_le_mul_of_nonneg_left hy.schedule.left q.setup.loss.pos.le)))
  have h₄ := hc' y.positive.le ((Nat.cast_le.mpr hz.face.bound).trans
    (b.r.count.trans (mul_le_mul_of_nonneg_left hz.schedule.left q'.setup.loss.pos.le)))
  refine (h.kernel_mean hσ hu hy.schedule hz.schedule hy.solution hz.solution p).trans
    ((add_le_add (add_le_add le_rfl (h₂.trans h₄)) (h₁.trans h₃)).trans_eq ?_)
  rw [hS]
  ring

end Critical.Shield.Reset
