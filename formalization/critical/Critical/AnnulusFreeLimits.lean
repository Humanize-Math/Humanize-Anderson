import Critical.AnnulusFreeDefect

/-! It suffices to suppress the tangent on ordinary-field exceptions.
The ordinary control outside those exceptions is at the threshold
N^(-1/8), while the all-tape pressure bound follows from the gap. -/
noncomputable section
namespace Critical.Tangent.GreenSum
open PAM4D FixedMass MeasureTheory RealAxis Trajectory.FirstContact
open scoped ENNReal FixedMass InnerProductSpace
local instance annularGTrialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 450000

variable {Ω : Type*} [MeasurableSpace Ω] {β : ℝ} (a b : Contact Ω β) (h : 2*b.S ≤ a.S)
  (D : UnitTorusOperator) (F T : Ω → UnitTorusOperator)

variable {N θ M : ℝ} {μ : Measure Ω}
local notation "K" => a.a.shortGreen a.s

open FreeSum (Bill)

def Localized (μ : Measure Ω) (f t : Ω → ℝ) (N M : ℝ) : Prop :=
  ∃ (E : Set Ω) (U : Ω → ℝ), MeasurableSet E ∧
    Bill μ U (fee N*M) ∧ (∀ᵐ z ∂μ, t z ≤ U z ∧ (z ∉ E → f z ≤ fee N*small N)) ∧
    eLpNorm U 128 (μ.restrict E) ≤ ENNReal.ofReal (fee N*(small N*M))

theorem Localized.suppressed {f t : Ω → ℝ} (p : Localized μ f t N M)
    (hn : 0 < N) (hm : 0 ≤ M) (ht : ∀ z, 0 ≤ t z) (hf : ∀ z, f z ≤ fee N) :
    Suppressed μ f t (fee N) (small N) M := by
  obtain ⟨E,U,hE,hU,h,h₀⟩ := p
  refine ⟨E,U,E.indicator U,hU,⟨?_,hU.meas.indicator hE,?_⟩,?_⟩
  · unfold fee small
    positivity
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict hE]
    exact h₀
  filter_upwards [h] with z hz
  have hh := (ht z).trans hz.1
  exact ⟨ht z,hz.1,by rw [Set.indicator]; split <;> first | exact hh | exact le_rfl,
    hf z,fun h => hz.1.trans_eq (Set.indicator_of_mem h _).symm,hz.2⟩

structure Limits (a b : Contact Ω β) (h : 2*b.S ≤ a.S) (D : UnitTorusOperator)
    (F T : Ω → UnitTorusOperator) (μ : Measure Ω) (N M : ℝ) : Prop where
  right : ∀ x y, Localized μ (pressure a b h F x) (heatedR a b h D T y) N M
  left : ∀ x y, Localized μ (pressure a b h F y) (heatedL a b h D T x) N M
  chargeR : ∀ y, Window μ (maskR a b h D T y) (fee N*(small N*M))
  chargeL : ∀ x, Window μ (maskL a b h D T x) (fee N*(small N*M))

variable {a b h D F T}
theorem Limits.green (u : Limits a b h D F T μ N M)
    (hp : Room N θ (roomCost β)) (hm : 0 ≤ M) {c : ℝ} (hc : |c| ≤ 1)
    (hd : ‖D‖ ≤ 4/b.S) (hs : a.S ≤ 1) (hr : a.S/b.S ≤ fee N)
    (he : ∀ z, a.G z - K = K * F z * K) (x y : UnitTorus) :
    eLpNorm (difference a b h D T c x y) 128 μ ≤
      ENNReal.ofReal (N^(1/5000:ℝ)*N^(-1/8:ℝ)*M/8) := by
  have hn := zero_lt_one.trans_le hp.positive
  have hf (w : UnitTorus) (z : Ω) : pressure a b h F w z ≤ fee N :=
    (later a z b.positive h hs w (F z) (he z)).2.trans hp.covers
  exact hp.pay hm
    ((u.right x y).suppressed hn hm (fun _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)) (hf x))
    ((u.left x y).suppressed hn hm (fun _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)) (hf y))
    (u.chargeR y) (u.chargeL x)
    (Filter.Eventually.of_forall (defect_price a b h D F T hc hd hs hp.covers hr he x y))

end Critical.Tangent.GreenSum
