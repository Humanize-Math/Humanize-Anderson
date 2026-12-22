import Critical.SpatialRestartOrbitWindows

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance orbitAdaptiveWindowsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {j : ℕ} {A A' : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

open Trajectory (Slot StripField activeStrip NearLip Ray direction)
local notation "Input" => ℝ × State × State


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Modes4" => Grid 4 → (ℕ → Ω) → ℝ
variable {n : ℕ} {w : Input} {a b : ℝ} {C E : ℝ}

variable {γ₁ : ℝ} {q₁ : Plan γ₁} {e₁ : Method q₁.setup}
variable {h : StripRange W φ m B J γ N}
local notation "Point" => StripPoint W φ m B J V N




variable {x y : State} {i : Cutoff}


variable {D₀ : ℝ} {g : Gauge W φ m.half B (scale j)}

variable [StandardBorelSpace Ω] [Nonempty Ω]

def AdaptiveBounds (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B γ R T ξ : ℝ) : Prop :=
  ∀ D₀ > (0:ℝ), ∀ᶠ J in atTop, ∀ β₀ > (0:ℝ),
    ∃ C₁ α₁ f : ℝ, 0 < f ∧ f ≤ d.s.β/2/32 ∧ 2 ≤ C₁ ∧ 0 < α₁ ∧ α₁ ≤ β₀ ∧
    ∃ K₀ A₀ : ℝ, 1 ≤ K₀ ∧ 0 ≤ A₀ ∧ ∀ᶠ j in atTop, ∀ {N : ℝ}, N ≤ scale j → scale j ≤ 2*N →
    ∀ g : Gauge W φ m.half B (scale j), ∀ p z : Record.Box, Ends (d.s.β/2) D₀ j p z →
      0 < Meter.arcWeight N j p z (LinearFlow.GridLine.count N) →
      g.PrefixRotatingCosts R T p z (-γ*N) N ξ J C₁ (α₁/N^(ξ/100000)) f K₀ A₀


def AdaptiveWindows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (B R ξ : ℝ) : Prop :=
  ∀ᶠ J in atTop, ∀ C ≥ (0:ℝ), ∀ β₀ > (0:ℝ),
    ∃ C₁ α₁ f K₀ : ℝ, 0 < f ∧ f ≤ γ/32 ∧ 2 ≤ C₁ ∧ 0 < α₁ ∧ α₁ ≤ β₀ ∧ 1 ≤ K₀ ∧
      ∀ᶠ N in atTop, ∀ {M : ℝ}, N ≤ M → M ≤ 2*N → ∀ g : Gauge W φ m B M, ∀ {y : ℝ},
      -M/100 ≤ y → y ≤ -(2*γ)*M → g.OrbitSupply y N J R C ξ C₁ (α₁/N^(ξ/100000)) f K₀ 106

theorem AdaptiveWindows.rotating (h : AdaptiveWindows W φ m.half B R ξ)
    (hγ : 2*d.s.β ≤ γ) (hu : γ ≤ 1/1000) (ht : 0 < T)
    (hterm : TerminalWindows W φ m.half B R T κ)
    (hclip : OffBall.Clipping W φ (crudePrice m.half+2) (B/2))
    (hcore : ∀ᶠ H in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Core W φ m.half B J H N)
    (hmass : MassWindows W φ m.half B R T κ) :
    AdaptiveBounds W φ m B γ R T ξ := by
  intro D₀ h₀
  obtain ⟨C,hC,hshort⟩ := hterm D₀ h₀
  obtain ⟨E,hE,hm⟩ := hmass D₀ h₀
  have hp := half_pos s.beta
  filter_upwards [h,free_levels hclip hcore R,eventually_gt_atTop T,eventually_gt_atTop E]
    with J hpost hfree hJ hE' β₀ hβ₀
  obtain ⟨C₁,α₁,f,K₀,hf,hf',hC₁,hα₁,hβ₁,hK₀,hp₀⟩ := hpost C hC β₀ hβ₀
  refine ⟨C₁,α₁,f,hf,hf',hC₁,hα₁,hβ₁,K₀,106,hK₀,by norm_num,?_⟩
  have hs₀ : Tendsto (fun j => 1/Real.sqrt (scale j)) atTop (𝓝 0) := by
    simpa only [one_div,Pi.inv_apply,Function.comp_def,Real.sqrt_inv,Real.sqrt_zero] using
      scale_tendsto.inv_tendsto_atTop.sqrt
  obtain ⟨n,hf₀⟩ := eventually_atTop.mp (hp₀.and
    ((Tangent.Origin.grows.eventually (eventually_ge_atTop D₀)).and (eventually_ge_atTop (1:ℝ))))
  filter_upwards [hshort,hm,scale_tendsto.eventually hfree,
    scale_tendsto.eventually (eventually_ge_atTop (2*n)),
    hs₀.eventually (ge_mem_nhds (show 0 < (d.s.β/2)/2048 by positivity)),
    scale_tendsto.eventually (first_windows B D₀),
    scale_tendsto.eventually (Trajectory.Body.Link.sufficient D₀ T)] with
    j hterm hmass hf₁ hlarge hs hw ht₀ N hl hn' g p z he hv
  obtain ⟨h₁,hD,hN⟩ := hf₀ N (by linarith only [hn',hlarge])
  have hn := zero_le_one.trans hN
  have hy : -(scale j)/100 ≤ -γ*N := by
    linarith only [mul_le_mul_of_nonneg_right hu hn,hl,hn]
  have hbound : -γ*N ≤ -(2*(d.s.β/2))*scale j := by
    linarith only [mul_le_mul_of_nonneg_right hγ hn,mul_le_mul_of_nonneg_left hn' s.beta.le]
  have hy₂ : -γ*N ≤ -(d.s.β/2)*scale j := hbound.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hp]) (scale_pos j).le)
  have hy₀ : -(scale j) ≤ -γ*N := by linarith only [hy,scale_pos j]
  exact OrbitSupply.costs (h₁ hl hn' g hy hbound) hy hJ he ht₀ ht hw hN hl hn' hv (hterm g).2 hC
    hbound hs (hf₁ g) (g.strip_shot hy₀ hy₂) (hmass g) hE hE' hD

end Batch
end Critical.Shield.Method.Vary

