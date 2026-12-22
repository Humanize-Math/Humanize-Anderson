import PaperAlignment.CommonAnchorSum

/-! Resolvent comparison at an arbitrary common measurement matrix. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAnchorComparisonUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {f : UnitTorus → UnitTorusL2} {U : Reference y} {V : Reference z} {γ : ℝ}

def AnchorComparison (P : ProbabilityMeasure Ω) (q q' : Plan β)
    {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1) (η M : ℝ) : Prop :=
  ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {m : Method q.setup} {m' : Method q'.setup} {a : Course (Space Ω) m} {b : Course (Space Ω) m'}
    {y z : Contact (Space Ω) β} {i j : ℕ} {n n' t D : ℝ},
    PricedEntry W a i n M t y hσ hu → PricedEntry W b j n' M t z hσ hu →
    Across a b D → t ≤ -(η*M)/2 →
    AnchorHeatRMS P a i t M hσ hu → AnchorHeatRMS P b j t M hσ hu →
    ∀ (U : Reference y) (V : Reference z), U.heat = V.heat → ∀ p : UnitTorus × UnitTorus,
      (∫ w, ‖anchorEntry U hσ hu w p - anchorEntry V hσ hu w p‖ ∂supply P) ≤
        Real.exp t^2*(D*(heatConstant (σ/2)/β)^2 + 2*Real.exp (-(η*M)/20))

theorem across_anchor_comparison (P : ProbabilityMeasure Ω) (q q' : Plan β)
    (hσ : 0 < σ) (hu : σ ≤ 1) (hη : β ≤ η) (hη' : η ≤ 1) :
    ∀ᶠ M in atTop, AnchorComparison P q q' hσ hu η M := by
  obtain ⟨γ,hγ,he⟩ := Shield.Spatial.anchor_envelope_bound hσ hu P q.beta (hη.trans hη')
  obtain ⟨D,hD,hm⟩ := shade_volume hγ
  have hp := q.beta.trans_le hη
  filter_upwards [he,layer_total q (σ/2) hD hp,layer_total q' (σ/2) hD hp,Shield.Spatial.face_large hp,
    eventually_poly (by positivity : 0 < η/2) 0 48,eventually_ge_atTop (0:ℝ)]
    with M he hc hc' hv hr hM
  intro W m m' a b y z i j n n' t K hy hz h ht fy fz U V hH p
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
  have heq := neg_injective (hy.solution.time.trans hz.solution.time.symm)
  have hS : y.S = Real.exp t^2 := by rw [←hy.solution.time]; rfl
  have h₁ := hy.schedule.sum_anchors hy.face hy.points hy.ready hz.ready hH heq hS
    (show AnchorRows P U hσ hu a.τ M from fy y hy.solution U) (show AnchorRows P V hσ hu b.τ M from fz z hz.solution V)
    (le_mul_of_one_le_left ((Real.exp_pos _).le.trans hy.schedule.bottom) (by norm_num))
    h.right hM hη hη' ht hs' hr' hγ hD (fun x => hm hw x) he p
  have h₂ := hz.schedule.sum_anchors hz.face hz.points hy.ready hz.ready hH heq hS
    (show AnchorRows P U hσ hu a.τ M from fy y hy.solution U) (show AnchorRows P V hσ hu b.τ M from fz z hz.solution V)
    h.left (le_mul_of_one_le_left ((Real.exp_pos _).le.trans hz.schedule.bottom) (by norm_num))
    hM hη hη' ht hs' hr' hγ hD (fun x => hm hw x) he p
  have h₃ := hc y.positive.le ((Nat.cast_le.mpr hy.face.bound).trans
    (a.r.count.trans (mul_le_mul_of_nonneg_left hy.schedule.left q.setup.loss.pos.le)))
  have h₄ := hc' y.positive.le ((Nat.cast_le.mpr hz.face.bound).trans
    (b.r.count.trans (mul_le_mul_of_nonneg_left hz.schedule.left q'.setup.loss.pos.le)))
  refine (h.anchor_mean hσ hu hH hy.schedule hz.schedule hy.solution hz.solution p).trans
    ((add_le_add (add_le_add le_rfl (h₂.trans h₄)) (h₁.trans h₃)).trans_eq ?_)
  rw [hS]
  ring

end Critical.Shield.Reset
