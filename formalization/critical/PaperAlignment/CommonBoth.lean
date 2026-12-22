import PaperAlignment.CommonClosed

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


open Topology
variable {σ A : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1} {D₀ : Set ℝ} {f : ℝ → Trajectory.Body}
  {s : Gauge W φ m B N}

open MatrixSmoothing

theorem StripChoice.prices (h : StripChoice W φ m B M x a)
    (hb : ∀ l ≥ M-1, ActualPrices W φ m B J A hσ hu l)
    (hx : Trajectory.Body.Safe β J M x) (ht : t ≤ -β*M)
    (hi : Face a t i) (hc : StrictPrefix a P i t A) :
    ∃ (y : Contact (Space Ω) β) (n : ℝ), PricedEntry W a i n M t y hσ hu := by
  rcases h with ⟨s,rfl⟩|⟨N,s,he,rfl⟩
  · obtain ⟨y,hy⟩ := (hb M (by linarith only)).2 s x i t hx hi hc
    exact ⟨y,_,hy⟩
  have hh : M-1 ≤ N := by linarith only [he,Nat.floor_le s.pos.le]
  obtain ⟨y,hy⟩ := rolling_prices s he (fun l h => hb l (hh.trans h)) hx ht hi hc
  exact ⟨y,_,hy⟩

def CommonKernels (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J A η : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1) (M : ℝ) : Prop :=
  Nonempty (Gauge W φ m B M) ∧
    ∀ (x x' : Trajectory.Body) (a b : Course (Space Ω) m) (t : ℝ) (i j : ℕ),
      Trajectory.Body.Safe β J M x → Trajectory.Body.Safe β J M x' → x.2 = x'.2 →
      StripChoice W φ m B M x a → StripChoice W φ m B M x' b →
      Face a t i → Face b t j → t ≤ -β*M → t ≤ -(η*M)/2 →
      StrictPrefix a P i t A → StrictPrefix b P j t A →
      ∃ y z : Contact (Space Ω) β, Solution a i t y ∧ Solution b j t z ∧
        ∀ p : UnitTorus × UnitTorus,
          (∫ w, ‖paperHeatEntry y hσ hu w p - paperHeatEntry z hσ hu w p‖ ∂supply P) ≤
            Real.exp t^2*(|x.1-x'.1| * (heatConstant σ/β)^2 + 2*Real.exp (-(η*M)/20))

theorem paper_common_both (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hb : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), Family m → 103 < m.H →
      β ≤ 10*q.δ → q.δ ≤ β → ∀ A J η : ℝ, β ≤ η → η ≤ 1 →
      ∀ {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1),
        ∀ᶠ M in atTop, CommonKernels W φ m B J A η hσ hu M := by
  filter_upwards [actual_prices W φ hb] with B he
  intro q m d hh hd hδ A J η hη hη' σ hσ hu
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he q m d hh hd hδ A J hσ hu)
  filter_upwards [eventually_ge_atTop (N+1),common_entry_comparison P q hσ hu hη hη']
    with M hm hk
  have hv (l : ℝ) (hl : M-1 ≤ l) := hN l (by linarith only [hm,hl])
  have hg := (hv M (by linarith only)).1
  refine ⟨hg,?_⟩
  intro x x' a b t i j hx hx' he ha hb hi hj ht ht' hc hc'
  obtain ⟨y,n,hy⟩ := ha.prices hv hx ht hi hc
  obtain ⟨z,n',hz⟩ := hb.prices hv hx' ht hj hc'
  exact ⟨y,z,hy.solution,hz.solution,hk hy hz (ha.pair hb hg.some hx hx' he) ht'⟩

theorem constructed_common_both (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hβ : 0 < β) (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      β ≤ 10*q.δ ∧ q.δ ≤ β ∧ m.ReadyBasis φ (2+1) B ∧
      ∀ A J η : ℝ, β ≤ η → η ≤ 1 → ∀ {σ : ℝ} (hσ : 0 < σ) (hs : σ ≤ 1),
        ∀ᶠ M in atTop, CommonKernels W φ m B J A η hσ hs M := by
  filter_upwards [paper_common_both W φ hu] with B he
  obtain ⟨q,m,hd,hδ,_,_,_,_,_,hh,_,hb,_,⟨d⟩,_⟩ :=
    Method.common_basis φ 2 B (fun _ : Fin 1 => pulse φ) (Density.normalize φ)
      (g := β) (M := 24) (K := 1) (C := 1) (H := 104)
      hβ hu hβ (by linarith) le_rfl zero_lt_one zero_lt_one (by norm_num)
  exact ⟨q,m,hd,hδ,hb,he q m d (by linarith only [hh]) hd hδ⟩

#print axioms constructed_common_both
end Critical.Shield.Reset
