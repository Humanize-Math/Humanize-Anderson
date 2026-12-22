import Critical.TransitArcVisitProbe

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcVisitCenterInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 610000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent

open Lens.FixedTrack



namespace VisitProbe
variable {l : ℕ → s.VisitProbe}

theorem moving_value (ht₀ : Tendsto (fun n => (l n).y) atTop (𝓝 y))
    (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (hi : ∀ n, (l n).index = j) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (ha : Tendsto a atTop (𝓝 w)) :
    ∀ᵐ z ∂ν₀,
      Tendsto (fun n => (l n).p.harmonic 0 (a n) z) atTop
        (𝓝 (visitRead 0 (Lens.triple (hw.self_of_nhds.contact hj hy) z,visitSettings 0 y))) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ha.eventually hw)
  let shift (n : ℕ) := n+N
  have hl : Tendsto shift atTop atTop := tendsto_add_atTop_nat N
  let b := a ∘ shift
  have hb (n : ℕ) : s.Room (b n) := hN _ (Nat.le_add_left _ _)
  have hc : Chord (fun _ => (1:ℝ)) (fun n => b n + (1:ℝ) • (0:Input)) b w 0 := by
    refine ⟨.of_forall fun _ => one_ne_zero,by simpa using ha.comp hl,ha.comp hl,?_⟩
    simp
  filter_upwards [continuous_seq hj hw ha] with z hz
  have he := triple_chord hw.self_of_nhds hj hy z (fun n => by simpa using hb n) hb hc (D:=0)
    ⟨hc.ne,by simpa only [smul_zero,add_zero] using hz.comp hl,hz.comp hl,
      by simpa only [smul_zero,add_zero,sub_self] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:Operator)) atTop (𝓝 0))⟩
  have hs : ContDiffAt ℝ 1 (visitRead 0) (Lens.triple
      (hw.self_of_nhds.contact hj hy) z,visitSettings 0 y) := by
    simpa only [show -(hw.self_of_nhds.contact hj hy).s = y from neg_neg y] using
      visit_smooth (hw.self_of_nhds.contact hj hy) z hw.self_of_nhds.near q.short 0
  have h := (visit_chord he (ht₀.comp hl) hs).snd
  apply (tendsto_add_atTop_iff_nat N).mp
  apply h.congr
  intro n
  exact ((l (shift n)).sample (hb n) hj hy (hi _) 0 z).symm

theorem moving_center (ht₀ : Tendsto (fun n => (l n).y) atTop (𝓝 y))
    (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (hi : ∀ n, (l n).index = j) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (ha : Tendsto a atTop (𝓝 w)) :
    let F := fun z => visitRead 0 (Lens.triple (hw.self_of_nhds.contact hj hy) z,visitSettings 0 y)
    ∀ᵐ z ∂ν₀, Tendsto (fun n => (l n).p.harmonicFluctuation (a n) z) atTop
      (𝓝 (F z - ∫ u, F u ∂ν₀)) := by
  intro F
  have hc := moving_value ht₀ hj hy hi hw ha
  let C := (195^2/(β/2)+195)/radiusTime y + 1
  have hb : ∀ᶠ n in atTop, ∀ᵐ z ∂ν₀, ‖(l n).p.harmonic 0 (a n) z‖ ≤ C := by
    have h₁ : Tendsto (fun n => radiusTime (l n).y) atTop (𝓝 (radiusTime y)) :=
      ht₀.rexp.pow 2
    have h₂ := (tendsto_const_nhds (x:=(195^2/(β/2)+195))).div h₁ (Mass.pos y).ne'
    filter_upwards [h₂.eventually (gt_mem_nhds (lt_add_one _)),ha.eventually hw] with n hn hw'
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact ((l n).p.iso_range hw' (l n).p.shot_unit z).trans (le_of_lt hn)
  have he : Tendsto (fun n => ∫ z, (l n).p.harmonic 0 (a n) z ∂ν₀) atTop (𝓝 (∫ z, F z ∂ν₀)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (.of_forall fun n => ((l n).p.harmonic_meas 0 _).aestronglyMeasurable)
      hb (integrable_const _) hc
  exact hc.mono fun _ hz => hz.sub he

end VisitProbe
end Gauge
end Critical.Shield.Method.Vary
