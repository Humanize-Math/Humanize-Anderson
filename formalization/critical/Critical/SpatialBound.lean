import Critical.SpatialWindow

/-! A microscopic ball bound at an arbitrarily small exponential loss.
The radius, envelope centers and exceptional indices may depend on the
individual sample. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {m : ℕ} {s τ β M A d H ε C : ℝ}

variable {a b : ℕ → ℝ} {κ J R : ℝ} {F : ℕ → UnitTorus → ℂ}
  {p : ℕ → UnitTorus → ℝ}

theorem Steps.ball (h : Steps a b F p m A J ε)
    (hd : 0 ≤ d) (hj : 0 ≤ J) (he : 0 ≤ ε) (hA : 0 ≤ A)
    (hr : Real.exp (-R) * (Real.exp J - 1) ≤ Real.exp d - 1)
    (hc : ∀ x, ((red m a p d R x).card:ℝ) * J ≤ H)
    (hε : ε*Real.exp H ≤ Real.exp (2*d)-Real.exp d)
    (hs : 0 < s) (hu : s ≤ 1) (hk : 0 ≤ κ)
    (hW : ∀ T ≥ 0, (∀ x, U a b F m x ≤ T) → ∀ x, W x s κ u ≤ s^2*(C*T)) :
    RMS u s ((Real.exp (κ*(1+2*Real.pi))*(C*(A*Real.exp (2*d*m+H))))^2) :=
  W_rms hs hu hk (hW _ (by positivity) (h.bound hd hj he hA hr hc hε))

def speed (β : ℝ) := β/6400

def History (u : UnitTorusL2) (τ β M κ A C H : ℝ) : Prop :=
  ∃ (m : ℕ) (s J ε R : ℝ) (a b : ℕ → ℝ) (F : ℕ → UnitTorus → ℂ) (p : ℕ → UnitTorus → ℝ),
    0 < s ∧ s ≤ 1 ∧ s ≤ 8*Real.sqrt τ ∧ (m:ℝ) ≤ 3*M ∧
    0 ≤ J ∧ 0 ≤ ε ∧
    Real.exp (-R) * (Real.exp J - 1) ≤ Real.exp (speed β) - 1 ∧
    ε*Real.exp H ≤ Real.exp (2*speed β)-Real.exp (speed β) ∧
    Steps a b F p m A J ε ∧ (∀ x, ((red m a p (speed β) R x).card:ℝ) * J ≤ H) ∧
    ∀ T ≥ 0, (∀ x, U a b F m x ≤ T) → ∀ x, W x s κ u ≤ s^2*(C*T)

theorem eventual_estimate (hβ : 0 < β) (hk : 0 ≤ κ) (hA : 0 ≤ A) (H C : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ {Z : Type} [MeasurableSpace Z] (μ : Measure Z)
      (u : Z → UnitTorusL2) (τ : ℝ),
      (∃ E, MeasurableSet E ∧ μ.real E ≤ Real.exp (-8*M) ∧
        ∀ z ∉ E, History (u z) τ β M κ A C H) → Estimate μ u τ β M := by
  let L := (Real.exp (κ*(1+2*Real.pi))*(C*A))^2 * Real.exp (2*H)
  have he := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop
    (by positivity : 0 < β/400))
  filter_upwards [he.eventually (eventually_ge_atTop L),eventually_ge_atTop (0:ℝ)]
    with M hM h₀
  intro Z mZ μ u τ hh
  obtain ⟨E,hm,hp,h⟩ := hh
  refine ⟨E,hm,hp,?_⟩
  intro z hz
  obtain ⟨m,s,J,ε,R,a,b,F,p,hs,hu,ht,hn,hj,he',hr,hε,g,hc,hW⟩ := h z hz
  have hd : 0 ≤ speed β := by unfold speed; positivity
  have hb := g.ball hd hj he' hA hr hc hε hs hu hk hW
  have hi : L ≤ Real.exp (β/400*M) := hM
  have h₁ : 4*speed β*m ≤ β/400*M := by
    unfold speed
    linarith only [mul_le_mul_of_nonneg_left hn hβ.le,mul_nonneg hβ.le h₀]
  refine ⟨s,hs,ht,fun x => (hb x).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  calc
    _ = L * Real.exp (4*speed β*m) := by
      unfold L
      rw [mul_pow,mul_pow C,mul_pow A,sq (Real.exp (2*speed β*m+H)),← Real.exp_add,
        show 2*speed β*m+H+(2*speed β*m+H) = 2*H+4*speed β*m by ring,Real.exp_add]
      ring
    _ ≤ Real.exp (β/400*M) * Real.exp (β/400*M) := mul_le_mul hi
      (Real.exp_le_exp.mpr h₁) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Critical.Shield.Spatial
