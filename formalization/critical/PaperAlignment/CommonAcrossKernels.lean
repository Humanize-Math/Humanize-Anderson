import PaperAlignment.CommonAcrossMass

/-! Two independent plans and screening methods at common input noise and parameters. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAcrossKernelsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def AcrossKernels (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (m' : Method q'.setup) (B J A η : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1) (M : ℝ) : Prop :=
  Nonempty (Gauge W φ m B M) ∧ Nonempty (Gauge W φ m' B M) ∧
    ∀ (x x' : Trajectory.Body) (a : Course (Space Ω) m) (b : Course (Space Ω) m') (t : ℝ) (i j : ℕ),
      Trajectory.Body.Safe β J M x → Trajectory.Body.Safe β J M x' → x.2 = x'.2 →
      StripChoice W φ m B M x a → StripChoice W φ m' B M x' b →
      Face a t i → Face b t j → t ≤ -β*M → t ≤ -(η*M)/2 →
      StrictPrefix a P i t A → StrictPrefix b P j t A →
      ∃ y z : Contact (Space Ω) β, Solution a i t y ∧ Solution b j t z ∧
        ∀ p : UnitTorus × UnitTorus,
          (∫ w, ‖paperHeatEntry y hσ hu w p - paperHeatEntry z hσ hu w p‖ ∂supply P) ≤
            Real.exp t^2*(|x.1-x'.1| * (heatConstant σ/β)^2 + 2*Real.exp (-(η*M)/20))

theorem paper_common_across (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hb : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q q' : Plan β) (m : Method q.setup) (m' : Method q'.setup),
      Family m → 103 < m.H → β ≤ 10*q.δ → q.δ ≤ β →
      Family m' → 103 < m'.H → β ≤ 10*q'.δ → q'.δ ≤ β →
      ∀ A J η : ℝ, β ≤ η → η ≤ 1 →
      ∀ {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1),
        ∀ᶠ M in atTop, AcrossKernels W φ m m' B J A η hσ hu M := by
  filter_upwards [actual_prices W φ hb] with B he
  intro q q' m m' d hh hd hδ d' hh' hd' hδ' A J η hη hη' σ hσ hu
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he q m d hh hd hδ A J hσ hu)
  obtain ⟨L,hL⟩ := eventually_atTop.mp (he q' m' d' hh' hd' hδ' A J hσ hu)
  filter_upwards [eventually_ge_atTop (N+1),eventually_ge_atTop (L+1),
    across_entry_comparison P q q' hσ hu hη hη'] with M hm hl hk
  have hv (l : ℝ) (hl : M-1 ≤ l) := hN l (by linarith only [hm,hl])
  have hv' (l : ℝ) (hl' : M-1 ≤ l) := hL l (by linarith only [hl,hl'])
  have hg := (hv M (by linarith only)).1
  have hg' := (hv' M (by linarith only)).1
  refine ⟨hg,hg',?_⟩
  intro x x' a b t i j hx hx' he ha hb hi hj ht ht' hc hc'
  obtain ⟨y,n,hy⟩ := ha.prices hv hx ht hi hc
  obtain ⟨z,n',hz⟩ := hb.prices hv' hx' ht hj hc'
  exact ⟨y,z,hy.solution,hz.solution,hk hy hz (ha.across hb hg.some hg'.some hx hx' he).1 ht'⟩

#print axioms paper_common_across
end Critical.Shield.Reset
