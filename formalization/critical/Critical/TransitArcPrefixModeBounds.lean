import Critical.TransitArcPrefixBounds
import Critical.TransitArcPrefixModeCosts

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcPrefixModeBudgetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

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

def PrefixModeBounds (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B γ R T K δ D ξ : ℝ) : Prop :=
  ∀ D₀ > (0:ℝ), ∃ C₀ Z₀ θ₁, ∃ rates : GridDrop.Rates (d.s.β/2) C₀ Z₀ θ₁,
    ∀ᶠ j in atTop, ∀ {N : ℝ}, N ≤ scale j → scale j ≤ 2*N →
    ∀ g : Gauge W φ m.half B (scale j), ∀ p z : Record.Box, Ends (d.s.β/2) D₀ j p z →
      0 < Meter.arcWeight N j p z (LinearFlow.GridLine.count N) →
      g.PrefixModeCosts R T p z (-γ*N) K N δ D ξ rates

theorem PrefixModeBounds.bounds (p : PrefixModeBounds W φ m B γ R T K δ D ξ)
    (hmass : MassWindows W φ m.half B R T κ)
    (hB : 0 < B) (hT : 0 < T) (hg : d.s.β ≤ γ) (hu : γ ≤ 1) (hk : Ample (K/2))
    (hd : 0 < δ) (hd' : δ < 1) (hD : 0 < D) (hD' : D ≤ (K/2)/4) (hξ₀ : 0 < ξ) (hξ : ξ < 1) :
    PrefixBounds W φ m B γ R T K δ D ξ := by
  intro D₀ h₀
  obtain ⟨C₀,Z₀,θ₁,rates,hp⟩ := p D₀ h₀
  obtain ⟨C,hC,hshort⟩ := hmass D₀ h₀
  obtain ⟨J,hJ,hTJ,hCJ⟩ := ((eventually_gt_atTop (800:ℝ)).and
    ((eventually_ge_atTop T).and (eventually_gt_atTop C))).exists
  let A := Meter.Trace.nearby.choose
  have hA : Meter.Trace.Near A := Meter.Trace.nearby.choose_spec
  have hb : 0 < d.s.β/2 := half_pos s.beta
  have hs₀ : Tendsto (fun j => 1/Real.sqrt (scale j)) atTop (𝓝 0) := by
    simpa only [one_div,Pi.inv_apply,Function.comp_def,Real.sqrt_inv,Real.sqrt_zero] using
      scale_tendsto.inv_tendsto_atTop.sqrt
  have ht := hs₀.eventually (ge_mem_nhds (show 0 < (d.s.β/2)/2048 by positivity))
  have hh : ∀ᶠ j in atTop, ∀ {N : ℝ}, N ≤ scale j → scale j ≤ 2*N →
      ReadyMesh (d.s.β/2) D₀ (K/2) A N δ →
      ∀ g : Gauge W φ m.half B (scale j), PrefixTests g γ N R T D₀ K δ D ξ := by
    filter_upwards [hp,clock_ranges hb hd hξ hD (K/2) D₀ B,angular_windows hD hξ₀ (d.s.β/2) K,
      scale_tendsto.eventually (moving_windows m.half φ B rates),hshort,ht,square_windows W φ m.half hB T,
      mark_windows W φ m.half hB hJ hTJ,
      scale_tendsto.eventually (first_windows B D₀),
      scale_tendsto.eventually (Trajectory.Body.Link.sufficient D₀ T)]
      with j h₁ hrange hang hcells hshort' hs hsq hmk hfirst hw N hl hm hf g a b e hv
    have hn := hf.fine.positive
    have hy : -γ*N ≤ -(d.s.β/2)*scale j := by
      linarith only [mul_le_mul_of_nonneg_left hm hb.le,mul_le_mul_of_nonneg_right hg hn.le]
    have hs' := g.strip_shot (show -scale j ≤ -γ*N by
      linarith only [hl,mul_le_mul_of_nonneg_right hu hn.le])
      hy
    exact (h₁ hl hm g a b e hv).arc hs' hB (by linarith only [hg,hu,hb]) hy
      hrange.1 hrange.2.1 (hrange.2.2 _ hm) (hang _ hm) hcells hd'.le e hw hT hs hA rfl (hsq hl hm g) (hmk hl hm g)
      (hshort' g) hC hCJ hfirst hf hk hl hm hd.le hD hD' hv
  filter_upwards [hh,(tendsto_add_atTop_nat 1).eventually hh,
    scale_tendsto.eventually (fine_large hb D₀ (K/2) A hd hd')] with j h₁ h₂ hf
  have he : scale (j+1) = 2*scale j := (scale_succ j).trans (mul_comm _ _)
  have hl := scale_mono (Nat.le_succ j)
  exact ⟨h₁ le_rfl (hl.trans he.le) hf,h₂ hl he.le hf⟩

end Batch
end Critical.Shield.Method.Vary
