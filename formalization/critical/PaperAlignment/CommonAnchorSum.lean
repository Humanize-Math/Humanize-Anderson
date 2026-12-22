import PaperAlignment.CommonAnchorFee

/-! Resolvent comparison at an arbitrary common measurement matrix. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAnchorSumUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def AnchorRows (P : ProbabilityMeasure Ω) {y : Contact (Space Ω) β} (U : Reference y)
    (hσ : 0 < σ) (hu : σ ≤ 1) (τ M : ℝ) :=
  ∀ x, ∀ τ' : ℝ, 0 < τ' → τ ≤ 9*τ' → 24*Real.sqrt τ' ≤ 1/2 →
    GoodRMS (supply P) (Shield.Spatial.anchorField U hσ hu x) τ' β M

theorem AnchorRows.apply {τ₀ τ : ℝ} (h : AnchorRows P U hσ hu τ₀ M)
    (he : Shield.Spatial.AnchorEnvelopeBound P β hσ hu γ M)
    (hp : PreparedEntry y t) (hw : Shield.Spatial.Small (Real.exp t))
    (ht : 0 < τ) (hn : 0 < n) (hl : Real.exp (-6*M) ≤ τ) (hv : τ ≤ Real.exp t^2)
    (hn' : n ≤ M) (hu' : τ/n^2 ≤ 1) (hr : τ₀ ≤ 9*τ) (hs : 24*Real.exp t ≤ 1/2)
    (x : UnitTorus) :
    Shield.Spatial.AnchorEnveloped P U hσ hu γ (Real.exp t) M τ n ht hn x := by
  apply he ht hn hp hw hl hv hn' hu'
  have hg : Real.sqrt τ ≤ Real.exp t := Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,hv⟩
  exact h x τ ht hr
    ((mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 24)).trans hs)

theorem Schedule.sum_anchors (s : Schedule W a n M)
    (hi : Face a t i)
    (hpa : PaidPoints W a n i)
    (h₁ : PreparedEntry y t) (h₂ : PreparedEntry z t)
    (ha : U.heat = V.heat) (hs : y.s = z.s) (hy : y.S = Real.exp t^2)
    {τ₀ τ₁ : ℝ} (f : AnchorRows P U hσ hu τ₀ M) (g : AnchorRows P V hσ hu τ₁ M)
    (hf : τ₀ ≤ 9*a.τ) (hg : τ₁ ≤ 9*a.τ)
    (hM : 0 ≤ M) (hη : β ≤ η) (hη' : η ≤ 1) (ht : t ≤ -(η*M)/2)
    (hw : Shield.Spatial.Small (Real.exp t)) (hr : 24*Real.exp t ≤ 1/2)
    (hγ : 0 < γ) (hD : 0 ≤ D) (hm : ∀ x, weight (shade γ (Real.exp t) x) ≤ D*Real.exp t^4)
    (he : Shield.Spatial.AnchorEnvelopeBound P β hσ hu γ M)
    (p : UnitTorus × UnitTorus) :
    s.anchorMean U V hσ hu p i ≤
      i*(y.S*layerConstant β (σ/2) q.setup.M D*Real.exp (-(η*M)/10)) := by
  have hc : y.S ≤ 1 := hy.trans_le (pow_le_one₀ hw.pos.le hw.unit)
  let F (k : ℕ) (w : Space Ω) :=
    ‖s.anchorInsertion U V (leg U.heat hσ hu y.positive) w p k‖
  have hI (k) : Integrable (F k) (supply P) := s.anchor_insert_integrable U V hs
    (anchorLegBound U hσ hu hc) p k
  unfold anchorMean
  rw [integral_finset_sum _ (fun k _ => hI k)]
  refine (Finset.sum_le_card_nsmul _ _ (y.S*layerConstant β (σ/2) q.setup.M D*Real.exp (-(η*M)/10)) (fun k hk => ?_)).trans_eq (by
    rw [Finset.card_range,nsmul_eq_mul])
  have hk' := Finset.mem_range.mp hk
  let τ := a.r.t (k+1)
  have hk'' : k+1 ≤ a.r.k := le_trans hk' hi.bound
  have hτ : 0 < τ := a.r.pos _
  have hx : a.τ ≤ τ := a.r.first _ hk''
  have hlow : Real.exp (-6*M) ≤ τ :=
    (Real.exp_le_exp.mpr (by linarith only [s.left])).trans (s.bottom.trans hx)
  have hn : τ/n^2 ≤ 1 := div_le_one_of_le₀ ((a.r.unit _ hk'').trans
    (one_le_pow₀ s.one)) (sq_nonneg _)
  have hlate : τ ≤ Real.exp t^2 := (a.r.increasing (show k+1 ≤ i from hk') hi.bound).trans (Shield.Spatial.face_times hi).1
  have h₃ := f.apply he h₁ hw hτ s.pos hlow hlate s.short hn
    (hf.trans (mul_le_mul_of_nonneg_left hx (by norm_num))) hr p.1
  have h₄ := g.apply he h₂ hw hτ s.pos hlow hlate s.short hn
    (hg.trans (mul_le_mul_of_nonneg_left hx (by norm_num))) hr p.2
  have hupper : depth τ ≤ 3*M := (depth_range a.r s.bottom hk'').2.trans
    (mul_le_mul_of_nonneg_left s.left (by norm_num))
  have hlower : η*M/2 ≤ depth τ := by
    rw [depth_time hτ,sq,←Real.exp_add,Real.exp_le_exp] at hlate
    linarith only [ht,hlate]
  exact (s.anchor_absolute_layer hs hc ha k (hpa k hk') hw.pos hy hγ (hm p.1) h₃ h₄).trans
    (layerPrice_decay q.beta hη hη' hM hτ q.setup.nonneg y.positive.le hD hlower hupper)

end Critical.Shield.Reset
