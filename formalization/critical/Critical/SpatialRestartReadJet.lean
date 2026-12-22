import Critical.SpatialRestartReadPart

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartJetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 830000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

local instance restartJetSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance restartJetBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
variable (h : s.Room w)
open Even.Pieces Alarm.OffBall.Collar
variable {ℓ : ℕ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "slotTape" => m.restoredTape W φ h.data.i s.grid j
local notation "localCost" => m.cost s.grid (⌊A⌋₊:ℝ) j

theorem read_match (hj : j < s.grid.k) (x : UnitTorus) {r R : ℝ} (hr : 0 < r)
    (hu : 2*r + m.padding φ h.data.i s.grid j ≤ R)
    (hq : SharedPrefix W ℓ (testing R x) μ) (hl : j < ℓ) :
    ∀ᵐ p ∂μ, matchOn j (slotTape p.1) (slotTape p.2) x r := by
  let E := testing r x
  have he : IsCompact E := Metric.isClosed_closedBall.isCompact
  have hh (v) (hv : v ∈ E) : Metric.closedBall v (m.padding φ h.data.i s.grid j) ⊆
      testing R x := by
    intro u hu'
    have h₁ := Metric.mem_closedBall.mp hv
    have h₂ := Metric.mem_closedBall.mp hu'
    exact Metric.mem_closedBall.mpr (by linarith only [h₁,h₂,hu,dist_triangle u v x,hr])
  filter_upwards [OffBall.saved_part φ h.data.i m s.grid hj hq hl he hh] with z hz
  intro l t ht
  exact congrArg (fun f : RegionalNoiseSample E => f ⟨t,ht⟩) (congrFun hz l)

theorem read_jet (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input)
    (hj : j < s.grid.k) (x : UnitTorus) {r R : ℝ} (hr : 0 < r + localCost)
    (hu : 2*(r + localCost) + 2*m.padding φ h.data.i s.grid j ≤ R)
    (hc : SharedPrefix W ℓ (testing R x) μ) (hl : j < ℓ) :
    ∀ᵐ p ∂μ, p.1 ∈ h.safe j → p.2 ∈ h.safe j →
      ∀ f : UnitTorusL2, Inside f x r →
      h.jet v s.surface j p.1 f = h.jet v s.surface j p.2 f := by
  obtain ⟨d⟩ := drive_exists hw v
  have hh : ∀ᵐ z ∂(ν₀).restrict (h.safe j), h.good j z :=
    (ae_restrict_mem (h.safe_meas hj.le)).mono fun _ hz => h.safe_good hz
  have hd := (ae_restrict_iff' (h.safe_meas hj.le)).mp
    (path_differential v hw s.surface_coupled hj.le hh _ d.tends)
  have he (n) : m.padding φ (d.along n).data.i s.grid j ≤ 2*m.padding φ h.data.i s.grid j := by
    have hs : (d.along n).data.i.ε ≤ 2*h.data.i.ε := d.size n
    unfold Method.padding
    refine max_le ?_ ?_
    · refine (mul_le_mul_of_nonneg_right hs φ.radius_nonneg).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
    · exact (le_max_right _ _).trans (le_mul_of_one_le_left
        (le_trans (mul_nonneg h.data.i.positive.le φ.radius_nonneg) (le_max_left _ _)) one_le_two)
  have hb : 0 ≤ m.padding φ h.data.i s.grid j := by
    unfold Method.padding
    exact le_trans (mul_nonneg h.data.i.positive.le φ.radius_nonneg) (le_max_left _ _)
  filter_upwards [hc.left.quasiMeasurePreserving.ae hd,
    hc.right.quasiMeasurePreserving.ae hd,h.read_match hj x hr (by linarith) hc hl,
    ae_all_iff.mpr (fun n => (d.along n).read_match hj x hr
      ((add_le_add_left (he n) _).trans hu) hc hl)] with p hp hq ha hg
  intro hu hv f hf
  have h₁ := (ContinuousLinearMap.apply ℂ UnitTorusL2 f).continuous.continuousAt.tendsto.comp
    (hp hu)
  have h₂ := (ContinuousLinearMap.apply ℂ UnitTorusL2 f).continuous.continuousAt.tendsto.comp
    (hq hv)
  refine tendsto_nhds_unique (h₁.congr fun n => ?_) h₂
  simp only [Function.comp_apply,ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply]
  rw [h.match_potential ha hf,(d.along n).match_potential (hg n) hf]

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Joint noise derivatives on a supported input depend only on the visible tape.
The two samples follow equal perturbations at each step of the difference quotient. -/
theorem read_rate (π : ℕ → H →L[ℝ] RealTorusL2) (hj : j ≤ s.grid.k)
    {U : Set UnitTorus} (hc : SharedPrefix W ℓ U μ) :
    ∀ᵐ p ∂μ, ∀ {x : UnitTorus} {R : ℝ},
      matchOn j (slotTape p.1) (slotTape p.2) x (R + m.cost s.grid ⌊A⌋₊ j) →
      ∀ d : H, ∀ f : UnitTorusL2, Inside f x R →
      h.jointRate π j p.1 d f = h.jointRate π j p.2 d f := by
  have hg := (h.accurate (j+1)).and (h.observed π hj)
  have he := hc.left
  have hf := hc.right
  filter_upwards [he.quasiMeasurePreserving.ae hg,hf.quasiMeasurePreserving.ae hg,
    paired_chords (h.measured_tape (j+1)) (h.shifts_tape (j+1)) he hf hg] with p hz hz' hr
  intro x R hm d f hh
  obtain ⟨r,u,v,ht,hu,ha,hb,hc⟩ := hr (h.combined π (j+1) d)
  have ha' := h.leg hj hz.2 (fun n => (hu n).1.2) ht
    (h.previous (j:=j) (π:=π) (d:=d) (a:=u) (z:=p.1) ha)
  have hb' := h.leg hj hz'.2 (fun n => (hu n).2.2) ht
    (h.previous (j:=j) (π:=π) (d:=d) (a:=v) (z:=p.2) hb)
  apply ext_inner_right ℂ
  intro g
  refine tendsto_nhds_unique ((ha'.slope f g).congr fun n => ?_) (hb'.slope f g)
  have hm' := h.visible_increment (hu n).1.1 (hu n).2.1 hz.1 hz'.1 (hc n) hm
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
    h.match_potential hm hh,h.match_potential hm' hh]

end Room
end Gauge
end Critical.Shield.Method.Vary
