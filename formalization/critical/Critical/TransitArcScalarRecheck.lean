import Critical.TransitArcScalarPaired
import Critical.SpatialRestartOrbitFrostRun
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPairedRecheckFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 120000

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

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

variable {h : s.Room w} {D₀ : ℝ}

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} (d : Board s (-A,x,0) N θ M)

open Room LinearFlow
open Tangent.Match

open Cubic.Feed (endPrice traceBudget)


theorem SensorSetup.return_grids {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ M in atTop, ∀ D₀ > (0:ℝ), ∀ᶠ N in atTop,
    ∀ {A y r v σ C₀ f d₀ U H : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic},
      s.OrbitSite b r v y N σ J R C₀ L →
      PathInputs W φ m B J R f d₀ N A hβ →
      PairedReturn s b L r v σ N θ M D₀ J R C₀ f d₀ (endCharge C₀ R U) H hβ →
      ∃ (d : Board s (-A,b r,0) N θ M) (p : FlatBoard d.room.self_of_nhds θ D₀),
        d.DecisionSignals ∧ d.SensorLine ∧
        d.Recheck (b:=b) (r:=r) p L J R C₀ U H v σ f d₀ := by
  have hc := h.transfer_paired hcover hsc hB family hnorm hT hh hδ hβ hg
  filter_upwards [hc] with R hc
  filter_upwards [hc,eventually_ge_atTop (0:ℝ)] with J hc hJ
  intro θ hθ ht
  have hu : θ ≤ 1/5000 := ht.trans (by norm_num)
  filter_upwards [hc θ hθ ht,eventually_gt_atTop (0:ℝ)] with M hc hM
  intro D₀ hD₀
  filter_upwards [hc,Tangent.Radii.regime (le_refl 0) hθ hu,
    paired_grids (W:=W) (φ:=φ) (m:=m) (B:=B) hβ hθ hu hM hD₀,
    eventually_ge_atTop |D₀|] with N hc hr hgr hn
  intro A y r v σ C₀ f d₀ U H s b L site hp hpair
  obtain ⟨d,p,hd,hp',hfil,hmend⟩ := hgr site.lower site.upper site.free.around
  have hline : d.SensorLine :=
    ⟨fun _ h' => d.room.self_of_nhds.rate_sensor h',
      fun l h' => d.room.self_of_nhds.contact_sensor h'.le (s.grid.arc_right l)⟩
  have hstep := hpair d p hd hp' hfil hmend d.sensor_signals hline (hn.trans site.lower) hp
  have hband := coupling_band d.fit site.safe
  have hg' := (hp.scalar site.interior site.safe site.free d.fit).positive
  have hq : (b r).2.1^2 * N ≤ 64 := (mul_comm _ _).le.trans hband.2
  have hcut : -A/100 < -β*A := by
    linarith only [s.pos,mul_le_mul_of_nonneg_right hβ s.pos.le]
  have hroll : Through (s.rolling A (b r)) P (-A/100) (2*R) := by
    apply (s.through s (b r) le_rfl rfl hcut).mpr
    intro i hi t ht₀ _
    have h₀ := site.interior.bound i hi t ht₀
    linarith only [h₀,abs_nonneg (heightAt (s.sample (b r)) P i t)]
  refine ⟨d,p,d.sensor_signals,hline,?_⟩
  intro a ha hearly hlate hprobe hL hm hl hrow
  have hgot := hstep a ha hearly hlate hprobe hL hm hl hrow
  have he : a • ((σ/a) • L) = σ • L := by
    rw [smul_smul,mul_div_cancel₀ _ (site.positive.trans_le ha).ne']
  have ht' := hc d (plate_grow hJ site.safe) hr hg' hq
    (v:=v) (L:=(σ/a) • L) (site.positive.trans_le ha) hm hL hl
  rw [he] at ht'
  exact ⟨hgot.free,ht' hearly hroll,hgot.tail⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
