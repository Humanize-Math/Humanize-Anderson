import PaperAlignment.PowerPeakFull

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall


open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At every inactive score, including the transition endpoint, every
finite derivative of the switch on an arbitrary smooth parameter family
vanishes. Shifting the score by a strictly negative offset first moves
the base point into the open region on which the switch is constant. -/
theorem inactive_derivatives (n : ℕ) {g : E → ℝ} (hg : ContDiff ℝ n g)
    {x : E} (hx : ψ (g x) = 0) : iteratedFDeriv ℝ n (ψ ∘ g) x = 0 := by
  have h₀ : 2*g x - 1/2 ≤ 0 := Real.smoothTransition.zero_iff_nonpos.mp hx
  let G (p : E × ℝ) := g p.1-p.2
  let F := ψ ∘ G
  have hg' : ContDiff ℝ n G := (hg.comp contDiff_fst).sub contDiff_snd
  have hψ : ContDiff ℝ n ψ := ψ_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hf : ContDiff ℝ n F := hψ.comp hg'
  have hc : Continuous (iteratedFDeriv ℝ n F) := hf.continuous_iteratedFDeriv le_rfl
  have he (r : ℝ) (hr : 0 < r) : iteratedFDeriv ℝ n F (x,r) = 0 := by
    have hu : G (x,r) < 1/4 := by change g x-r < 1/4;linarith
    have hh : F =ᶠ[𝓝 (x,r)] (fun _ => 0) := by
      filter_upwards [hg'.continuous.continuousAt.eventually (gt_mem_nhds hu)] with p hp
      exact ψ_off (show G p < 1/4 from hp).le
    have ht : F =ᶠ[𝓝[Set.univ] (x,r)] (fun _ => 0) := by simpa only [nhdsWithin_univ] using hh
    rw [← iteratedFDerivWithin_univ,ht.iteratedFDerivWithin_eq hh.self_of_nhds n,
      iteratedFDerivWithin_univ,iteratedFDeriv_zero_fun]
    rfl
  have ht : Tendsto (fun r : ℝ => (x,r)) (𝓝[>] 0) (𝓝 (x,0)) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  have hz : iteratedFDeriv ℝ n F (x,0) = 0 :=
    tendsto_nhds_unique (hc.continuousAt.tendsto.comp ht)
      (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun r hr => (he r hr).symm))
  let L : E →L[ℝ] E × ℝ := (ContinuousLinearMap.id ℝ E).prod 0
  have hl : ψ ∘ g = F ∘ L := by
    funext y
    change ψ (g y) = ψ (g y-0)
    rw [sub_zero]
  rw [hl,L.iteratedFDeriv_comp_right hf x le_rfl,show L x = (x,0) by rfl,hz]
  ext v
  rfl

def triggerScore (h : s.Room w) (j : ℕ) (z : ℕ → Ω) (u : UnitTorus) :=
  m.d.spread (Real.sqrt_pos.mpr (s.grid.pos (j+1))) (h.output j z) u +
    j₀ (m.input W s.grid ⌊A⌋₊ j (restore W z) u)

theorem triggerScore_eq (h : s.Room w) (j : ℕ) (z : ℕ → Ω) (u : UnitTorus) :
    ψ (h.triggerScore j z u) = h.mask j z u := by rw [h.mask_eq];rfl

theorem mask_support_all (h : s.Room w) (j : ℕ) (z : ℕ → Ω)
    (n : ℕ) (g : E → UnitTorus → ℝ) (x : E)
    (hg : ∀ u, ContDiff ℝ n (fun v => g v u))
    (he : ∀ u, g x u = h.triggerScore j z u) :
    Function.support (fun u => iteratedFDeriv ℝ n (fun v => ψ (g v u)) x) ⊆
      Function.support (h.mask j z) := by
  intro u hu hh
  refine hu (inactive_derivatives n (hg u) ?_)
  change ψ (g x u) = 0
  rw [he,h.triggerScore_eq]
  exact hh

theorem mask_alarm_all (h : s.Room w) (j : ℕ) (z : ℕ → Ω)
    (n : ℕ) (g : E → UnitTorus → ℝ) (x : E)
    (hg : ∀ u, ContDiff ℝ n (fun v => g v u))
    (he : ∀ u, g x u = h.triggerScore j z u)
    (i : Fin (s.grid.tiles j).n) (hz : z ∉ h.alarmCell j i) :
    ∀ u, (s.grid.tiles j).label u = i →
      iteratedFDeriv ℝ n (fun v => ψ (g v u)) x = 0 := by
  rw [h.alarmCell_eq] at hz
  intro u hu
  by_contra hv
  exact hz ⟨u,hu,h.mask_support_all j z n g x hg he hv⟩
end Critical.Shield.Method.Vary.Gauge.Room
end
