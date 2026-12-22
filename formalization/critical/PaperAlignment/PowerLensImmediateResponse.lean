import PaperAlignment.PowerLensImmediateSum
import PaperAlignment.PowerLensImmediateProject
import PaperAlignment.PowerLensImmediatePrefix
import PaperAlignment.PowerLensImmediateGenerate
import PaperAlignment.PowerLensImmediateHeight

/-! A capped response of the entire recent prefix, on a single gate. -/

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulImmediateResponseulMildReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y

set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

variable {i l k : ℕ}


variable [HeatRatio]
open Shot Tangent.FreeSum Alarm.OffBall
variable {r D v g : ℕ} {a₁ H κ G N₁ Q : ℝ} {X : TangentV} {E S : Set (ℕ → Ω)}
local notation "σ₀" => scaling w A (r₀) X

theorem immediate_response
    (h : d.Register J j l (j-r) D 15 a₁ (Real.exp (L*A)) X)
    (hrest : d.Restarts j l (j-r) D 15 a₁ (Real.exp (L*A)) X)
    (hk : k ≤ j+1) (hm : Margin A θ D v) (hh : 0 ≤ H) (hσ₀ : (σ₀) ≤ Real.exp (13*A)*H)
    (ha : (σ₀)*a₁ ≤ A^g * H)
    (hreg : Regime C N θ) (hn : 2 ≤ N) (hr : recentDepth θ ≤ r)
    (hD : r+5 ≤ D) (hjk : j ≤ k) (hφ : 2*φ.radius ≤ A) (hμ : m.d.φ.radius ≤ A)
    (hy : rad j ≤ Real.exp y) (hy' : Real.exp y ≤ rad (j+1))
    (hu : Real.exp y ≤ 1) (hp : 0 < κ) (hg : 0 ≤ G)
    (hE : MeasurableSet E) (hw : d.MildMotionGradient e hσ E κ G)
    (hs : MeasurableSet S)
    (he : ∀ u, Cloud.SmallConclusion ν₀
      (rawInfo W (Metric.closedBall u (sensorRadius s l))).space S A N₁ Q)
    (p : PT) :
    Capped ((ν₀).restrict (E ∩ S)) 128 (d.RecentVelocity hσ e k X p)
      ((G*Real.exp (-κ*(dist p.1 p.2/Real.exp y))) * (packing (κ/2) *
      (A^(-N₁/128)*(A^(overhead θ D + g)*H)+
        Real.exp (-Q*A/256)*(Real.exp ((L+14)*A)*H)+(A^(36+v))⁻¹*H))) := by
  obtain ⟨i,hi,hir,hend⟩ : ∃ i, i ≤ k ∧ j-r ≤ i ∧
      motionEnd N A θ y k = Finset.Ico i k := by
    rcases immediate_index d.fit hreg hn hk h.last.le (hk.trans h.last) hy with
      ⟨i,hi,hir,hend⟩ | he'
    · exact ⟨i,hi,by omega,hend⟩
    exact ⟨k,le_rfl,by omega,by simp [he']⟩
  have hwg := d.wide_guard (hk.trans h.last) hreg h.plate ((Nat.cast_le.mpr hk).trans h.length)
    hφ hμ (r:=r+1) (by omega : r+1+4 ≤ D) (by omega : k ≤ i+(r+1))
  have hr' : Real.exp y ≤ 2*A^3*rad k := by
    have hA := d.fit.positive.le.trans d.fit.low
    refine hy'.trans ((immediate_rad d.fit hreg hk h.last).trans ?_)
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hA (by omega : j+1-k ≤ 3)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))) (d.fit.pos (hk.trans h.last)).le
  obtain ⟨b⟩ := Seed.cover (Real.exp_pos y)
  have he' : ∀ᵐ z ∂(ν₀).restrict (E ∩ S), z ∈ E ∩ S := ae_restrict_mem (hE.inter hs)
  refine (mild_motion_sep hσ (by decide : 128 ≠ 0) hg (Real.exp_pos y) hu hp
    (μ:=(ν₀).restrict (E ∩ S)) (a:=d.point e) (h:=d.room.self_of_nhds) (k:=obs)
    (n:=last+1) ?_ p b (fun z => d.completeNoise (hk.trans h.last) X z -
      d.completeNoise (hi.trans (hk.trans h.last)) X z) ?_).major ?_
  · filter_upwards [he',ae_mono Measure.restrict_le_self hw] with z hz hz'
    exact hz' hz.1
  · intro j₀
    refine ((d.immediate_hit_prefix h hrest hk hm hh hσ₀ ha hir (b.center j₀) hs he).mono_measure
      (Measure.restrict_mono inter_subset_right le_rfl)).major ?_
    filter_upwards [ae_mono Measure.restrict_le_self (d.immediate_projection b j₀ hi
         (hk.trans h.last) X hwg hr')] with z hz
    exact hz.trans (Real.le_norm_self _)
  · filter_upwards [ae_mono Measure.restrict_le_self (d.immediate_sum e hσ hi
      (hk.trans h.last) X)] with z hz
    unfold RecentVelocity
    rw [hend,hz p]

end Board
end Gauge
end Critical.Shield.Method.Vary
end
