import PaperAlignment.CommonAcrossMoment

/-! Two independent plans and screening methods at common input noise and parameters. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAcrossMomentsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Comparison RealAxis

def KineticAcross (P : ProbabilityMeasure Ω) (a : Course (Space Ω) m) (b : Course (Space Ω) m')
    (i j : ℕ) (t M C γ D : ℝ) : Prop :=
  (∀ k : Grid 4, |difference (measuredMean P a i t) k - difference (measuredMean P b j t) k| ≤
    Comparison.price C γ (Real.exp t) M D k) ∧
  ∀ (L : KineticMatrix) (u v : Fin 4),
    |measuredMatrix P a i t L u v - measuredMatrix P b j t L u v| ≤
      three (Comparison.price C γ (Real.exp t) M D) u v


def AcrossMoments (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (m' : Method q'.setup) (B J A η : ℝ)
    (σ C γ L c R M : ℝ) : Prop :=
  Nonempty (Gauge W φ m B M) ∧ Nonempty (Gauge W φ m' B M) ∧
    ∀ (x x' : Trajectory.Body) (a : Course (Space Ω) m) (b : Course (Space Ω) m') (t : ℝ) (i j : ℕ),
      Trajectory.Body.Safe β J M x → Trajectory.Body.Safe β J M x' → x.2 = x'.2 →
      StripChoice W φ m B M x a → StripChoice W φ m' B M x' b →
      Face a t i → Face b t j → t ≤ -β*M → t ≤ -(η*M)/2 →
      StrictPrefix a P i t A → StrictPrefix b P j t A →
      let D := |x.1-x'.1| * (heatConstant σ/β)^2 + 2*Real.exp (-(η*M)/20)
      KineticAcross P a b i j t M C γ D ∧
      |measuredVariance P a i t - measuredVariance P b j t| ≤ variancePrice C L c (Real.exp t) M D ∧
      ∀ δ K : ℝ, 0 < δ → 0 < K →
      δ ≤ Real.sqrt (measuredMatrix P a i t (Trajectory.Body.G x)).det →
      0 ≤ (measuredMatrix P b j t (Trajectory.Body.G x')).det →
      1/(K*M) ≤ measuredVariance P a i t → 1/(K*M) ≤ measuredVariance P b j t →
      |measuredClock P a i t (Trajectory.Body.G x) - measuredClock P b j t (Trajectory.Body.G x')| ≤
        clockPrice C γ C L c R δ K (Real.exp t) M D

/-- Different admissible plans and methods on the two strips.  The bounds on
the Fourier, matrix and variance differences need no denominator hypotheses.
Only for the final ratio do we use the regime of §3. -/
theorem paper_moments_across (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hb : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q q' : Plan β) (m : Method q.setup) (m' : Method q'.setup),
      Family m → 103 < m.H → β ≤ 10*q.δ → q.δ ≤ β →
      Family m' → 103 < m'.H → β ≤ 10*q'.δ → q'.δ ≤ β →
      ∀ A J η : ℝ, β ≤ η → η ≤ 1 →
      ∀ {σ : ℝ}, 0 < σ → σ ≤ 1 →
        ∃ C γ L c R : ℝ, 0 ≤ C ∧ 0 < γ ∧ 0 ≤ L ∧ 0 < c ∧ 0 ≤ R ∧
          ∀ᶠ M in atTop, AcrossMoments W φ m m' B J A η σ C γ L c R M := by
  filter_upwards [paper_common_across W φ hb,paper_common_covariance_tail (β := β) W φ]
    with B he hv
  intro q q' m m' d hh hd hδ d' hh' hd' hδ' A J η hη hη' σ hσ hu
  obtain ⟨C,γ,hC,hγ,h⟩ := paper_common_heat_tail P q.beta hσ hu
  obtain ⟨L₁,c₁,hL₁,hc₁,hV₁⟩ := hv q m d.profiles hd hσ hu
  obtain ⟨L₂,c₂,hL₂,hc₂,hV₂⟩ := hv q' m' d'.profiles hd' hσ hu
  obtain ⟨R,hR,hS⟩ := matrix_size P q.beta hσ hu
  let L := max L₁ L₂
  let c := min c₁ c₂
  have hc₀ : 0 < c := lt_min hc₁ hc₂
  have hL : 0 ≤ L := hL₁.trans (le_max_left _ _)
  refine ⟨C,γ,L,c,R,hC,hγ,hL,hc₀,hR,?_⟩
  filter_upwards [h,hV₁,hV₂,hS,he q q' m m' d hh hd hδ d' hh' hd' hδ' A J η hη hη' hσ hu,
    eventually_ge_atTop (64:ℝ),eventually_ge_atTop (48/γ),eventually_ge_atTop (84/c)]
    with M hT h₄ h₅ hs₀ hk hm hg₀ hc₃
  have hM : 0 < M := by linarith only [hm]
  refine ⟨hk.1,hk.2.1,?_⟩
  intro x x' a b t i j hx hx' he ha hb hi hj ht ht' hc hc'
  obtain ⟨y,z,hy,hz,hk'⟩ := hk.2.2 x x' a b t i j hx hx' he ha hb hi hj ht ht' hc hc'
  obtain ⟨G,hG,ha',hs,_⟩ := ha.prepared hx hi hy
  have he' := (ha.across hb hk.1.some hk.2.1.some hx hx' he).1
  have hz' : z.a = matrixHeat G hG :=
    hz.symbol.trans (he'.symbol.symm.trans (hy.symbol.symm.trans ha'))
  have h₀ : z.S = y.S := by
    rw [Contact.S,Contact.S,neg_injective (hz.time.trans hy.time.symm)]
  have hl : Real.exp (-6*M) ≤ Real.exp t^2 := by
    let s := actual_schedule hk.1.some x
    exact (Real.exp_le_exp.mpr (by linarith only [s.left])).trans
      (s.bottom.trans ((ha.origin hk.1.some).2.2.1.trans
        ((a.r.first _ hi.bound).trans (Spatial.face_times hi).1)))
  have ht₀ := ht.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le) hM.le)
  have ht₁ : Real.exp t^2 ≤ 1 := pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr ht₀)
  let D := |x.1-x'.1| * (heatConstant σ/β)^2 + 2*Real.exp (-(η*M)/20)
  have h₁ : Short y hσ hu (Real.exp t) C γ := hT ha hx hi hy ht
  have h₂ : Short z hσ hu (Real.exp t) C γ := hT hb hx' hj hz ht
  have h₃ (k : Grid 4) := Comparison.scalar_comparison h₁ h₂ P hG
    (by rw [ha'];rfl) (by rw [hz'];rfl) k h₀ (Real.exp_pos t) hC hM
    (show 0 ≤ D by unfold D; positivity) hs hl ht₁
    (by rw [mul_comm];exact (div_le_iff₀ hγ).mp hg₀) hk'
  have hf₁ := (h₄.2 ha hx hi hy ht).relax (Real.exp_pos _) hL₁ (le_max_left L₁ L₂)
    (min_le_left c₁ c₂)
  have hf₂ := (h₅.2 hb hx' hj hz ht).relax (Real.exp_pos _) hL₂ (le_max_right L₁ L₂)
    (min_le_right c₁ c₂)
  have hv := variance_across h₁.bounded h₂.bounded P
    (by rw [ha'];exact TwoLoop.Physical.symbol_zero)
    (by rw [hz'];exact TwoLoop.Physical.symbol_zero)
    hy hz hf₁ hf₂ (Real.exp_pos t) hC hL hc₀ hM
    (show 0 ≤ D by unfold D; positivity) hs (h₀.trans hs) hl
    (by rw [mul_comm];exact (div_le_iff₀ hc₀).mp hc₃) hk'
  have hk' (L : KineticMatrix) := measure_across hy hz L P h₃
  refine ⟨⟨?_,hk'⟩,hv,?_⟩
  · rw [measured_eq hy P,measured_eq hz P]
    exact h₃
  intro δ K hδ hK hl hr hv₁ hv₂
  have hg : Trajectory.Body.G x = Trajectory.Body.G x' := by
    obtain ⟨u,v⟩ := x
    obtain ⟨u',v'⟩ := x'
    change v = v' at he
    subst v'
    rfl
  have hG : matrixCube (Trajectory.Body.G x) (1/8) :=
    Trajectory.Body.cube x (hx.small.trans (one_div_le_one_div_of_le (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith only [hm]))))
  rw [← hg] at hr ⊢
  exact root_ratio (mul_pos hK hM) hv₁ hv₂ hδ (hs₀ ha hx hi hy ht hG) (hs₀ hb hx' hj hz ht hG)
    (fun u v => (hk' (Trajectory.Body.G x) u v).trans (price_uniform _ _ _)) hl hr hv

#print axioms paper_moments_across
end Critical.Shield.Reset
