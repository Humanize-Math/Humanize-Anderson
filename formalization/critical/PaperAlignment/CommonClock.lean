import PaperAlignment.CommonRatio

/-! The moment clock at the same physical radius, including either strip at a boundary. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonClockTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



open Comparison MatrixSmoothing RealAxis
variable {A σ γ : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1}

/-- The measured matrix is based at the common physical matrix.  The lower
bounds are the uniform nondegeneracy and variance regime in §3. -/
def CommonClock (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J A η σ C γ E L c R M : ℝ) : Prop :=
  Nonempty (Gauge W φ m B M) ∧
    ∀ (x x' : Trajectory.Body) (a b : Course (Space Ω) m) (t : ℝ) (i j : ℕ),
      Trajectory.Body.Safe β J M x → Trajectory.Body.Safe β J M x' → x.2 = x'.2 →
      StripChoice W φ m B M x a → StripChoice W φ m B M x' b →
      Face a t i → Face b t j → t ≤ -β*M → t ≤ -(η*M)/2 →
      StrictPrefix a P i t A → StrictPrefix b P j t A →
      ∀ δ K : ℝ, 0 < δ → 0 < K →
      δ ≤ Real.sqrt (measuredMatrix P a i t (Trajectory.Body.G x)).det →
      0 ≤ (measuredMatrix P b j t (Trajectory.Body.G x')).det →
      1/(K*M) ≤ measuredVariance P a i t → 1/(K*M) ≤ measuredVariance P b j t →
      |measuredClock P a i t (Trajectory.Body.G x) - measuredClock P b j t (Trajectory.Body.G x')| ≤
        clockPrice C γ E L c R δ K (Real.exp t) M
          (|x.1-x'.1| * (heatConstant σ/β)^2 + 2*Real.exp (-(η*M)/20))

theorem paper_common_clock (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hb : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), Family m → 103 < m.H →
      β ≤ 10*q.δ → q.δ ≤ β → ∀ A J η : ℝ, β ≤ η → η ≤ 1 →
      ∀ {σ : ℝ}, 0 < σ → σ ≤ 1 →
        ∃ C γ E L c R : ℝ, 0 ≤ C ∧ 0 < γ ∧ 0 ≤ E ∧ 0 ≤ L ∧ 0 < c ∧ 0 ≤ R ∧
          ∀ᶠ M in atTop, CommonClock W φ m B J A η σ C γ E L c R M := by
  filter_upwards [paper_common_both W φ hb,paper_common_kinetic W φ hb,
    paper_common_variance W φ hb] with B he hk hv
  intro q m d hh hd hδ A J η hη hη' σ hσ hu
  obtain ⟨C,γ,hC,hγ,hK⟩ := hk q m d hh hd hδ A J η hη hη' hσ hu
  obtain ⟨E,L,c,hE,hL,hc,hV⟩ := hv q m d hh hd hδ A J η hη hη' hσ hu
  obtain ⟨R,hR,hS⟩ := matrix_size P q.beta hσ hu
  refine ⟨C,γ,E,L,c,R,hC,hγ,hE,hL,hc,hR,?_⟩
  filter_upwards [he q m d hh hd hδ A J η hη hη' hσ hu,hK,hV,hS,
    eventually_ge_atTop (64:ℝ)] with M h₀ hk hv hs hm
  refine ⟨h₀.1,?_⟩
  intro x x' a b t i j hx hx' he ha hb hi hj ht ht' hc hc' δ K hδ hK hl hr hv₁ hv₂
  obtain ⟨y,z,hy,hz,_⟩ := h₀.2 x x' a b t i j hx hx' he ha hb hi hj ht ht' hc hc'
  have hg : Trajectory.Body.G x = Trajectory.Body.G x' := by
    obtain ⟨u,v⟩ := x
    obtain ⟨u',v'⟩ := x'
    change v = v' at he
    subst v'
    rfl
  have hG : matrixCube (Trajectory.Body.G x) (1/8) :=
    Trajectory.Body.cube x (hx.small.trans (one_div_le_one_div_of_le (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith only [hm]))))
  have hk' := (hk.2 x x' a b t i j hx hx' he ha hb hi hj ht ht' hc hc').2 (Trajectory.Body.G x)
  have hv' := hv.2 x x' a b t i j hx hx' he ha hb hi hj ht ht' hc hc'
  rw [← hg] at hr ⊢
  have hM : 0 < M := by linarith only [hm]
  exact root_ratio (mul_pos hK hM) hv₁ hv₂ hδ (hs ha hx hi hy ht hG) (hs hb hx' hj hz ht hG)
    (fun u v => (hk' u v).trans (price_uniform _ _ _)) hl hr hv'

#print axioms paper_common_clock
end Critical.Shield.Reset
