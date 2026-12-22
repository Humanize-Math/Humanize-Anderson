import PaperAlignment.CommonSum

/-! Resolvent form of the rescaled kernel difference. The two insertion
histories enter linearly, with opposite signs. -/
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

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}


open MatrixSmoothing
variable {σ γ : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1}

def GoodComparison (P : ProbabilityMeasure Ω) (q : Plan β)
    {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1) (η M : ℝ) : Prop :=
  ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {m : Method q.setup} {a b : Course (Space Ω) m}
    {y z : Contact (Space Ω) β} {i j : ℕ} {n n' t D : ℝ},
    PricedEntry W a i n M t y hσ hu → PricedEntry W b j n' M t z hσ hu →
    Common a b D → t ≤ -(η*M)/2 →
    ∀ p : UnitTorus × UnitTorus,
      (∫ w, ‖paperHeatEntry y hσ hu w p - paperHeatEntry z hσ hu w p‖ ∂supply P) ≤
        Real.exp t^2*(D*(heatConstant σ/β)^2 + 2*Real.exp (-(η*M)/20))

theorem common_entry_comparison (P : ProbabilityMeasure Ω) (q : Plan β)
    (hσ : 0 < σ) (hu : σ ≤ 1) (hη : β ≤ η) (hη' : η ≤ 1) :
    ∀ᶠ M in atTop, GoodComparison P q hσ hu η M := by
  obtain ⟨γ,hγ,he⟩ := Shield.Spatial.envelope_bound hσ hu P q.beta (hη.trans hη')
  obtain ⟨D,hD,hm⟩ := shade_volume hγ
  have hp := q.beta.trans_le hη
  filter_upwards [he,layer_total q σ hD hp,Shield.Spatial.face_large hp,
    eventually_poly (by positivity : 0 < η/2) 0 48,eventually_ge_atTop (0:ℝ)]
    with M he hc hv hr hM
  intro W m a b y z i j n n' t K hy hz h ht p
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
  have h₄ := hc y.positive.le ((Nat.cast_le.mpr hz.face.bound).trans
    (b.r.count.trans (mul_le_mul_of_nonneg_left hz.schedule.left q.setup.loss.pos.le)))
  refine (h.kernel_mean hσ hu hy.schedule hz.schedule hy.solution hz.solution p).trans
    ((add_le_add (add_le_add le_rfl (h₂.trans h₄)) (h₁.trans h₃)).trans_eq ?_)
  rw [hS]
  ring

end Critical.Shield.Reset
