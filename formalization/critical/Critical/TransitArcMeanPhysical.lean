import Critical.TransitArcMotionPhysical
import Critical.TransitArcMeanSource
import Critical.TransitArcMeanTransfer

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcMeanPhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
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

namespace Room

variable (h : s.Room w)
local instance arcMeanPhysicalSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcMeanPhysicalBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Channel
open scoped ScoreNoise

open Tangent.Cylindrical.Local


open LinearFlow.Meter Shield.Alarm.OffBall
attribute [local instance] dual


variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {x : State}
  {α β₀ : ℝ} {a L₀ a₀ : Coordinates.Kinetic} {t ξ σ κ C D₀ : ℝ} {Y : (ℕ → Ω) → Operator}
  {p : Seed.Cover (Real.sqrt t)} {hr : 0 < t/512}


open LinearFlow.Meter.Trace.Growth
local notation "τ" => RealAxis.HeatSymbol.time


open Coordinates




variable {δ : ℝ}

def RawMotion.net {h : s.Room (-A,x,0)} (d : h.RawMotion j Γ I)
    (t : ℝ) (a : Coordinates.Kinetic) (Y : (ℕ → Ω) → Operator) :=
  LinearFlow.Meter.moved (s.gridPhase j x) t a (d.marked t a Y) (kinetic x)

def PhysicalBalance {h : s.Room (-A,x,0)} (d : h.RawMotion j Γ I)
    (t : ℝ) (a : Coordinates.Kinetic) (Y : (ℕ → Ω) → Operator)
    (L : Coordinates.Kinetic) (σ ε : ℝ) : Prop :=
  ∀ l m, |LinearFlow.Meter.cosine (LinearFlow.Meter.mean ν₀
    (LinearFlow.Meter.signal t (kinetic x) (d.net t a Y)) + metricSymbol (σ • L)) l m| ≤ ε*σ/4

theorem PhysicalMotion.compare {h : s.Room (-A,x,0)} {d : h.RawMotion (s.grid.firstFace y) Γ I}
    {hr : 0 < τ (-y)/512} (e : PhysicalMotion d hr a Y σ N ξ C α)
    (w : MotionReady W φ m B ξ C α N) (hn : N ≤ A)
    (p : s.Shot y) (hl : -A ≤ y) (hy : y < -β*A) (hs : 0 ≤ σ)
    (hf : Secure (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) (kinetic x) (τ (-y)/(β/2)))
    (ha : LinearFlow.Meter.Safe (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) a (τ (-y)/(β/2)))
    (q₀ : KernelReader W Y) (hx : ‖kinetic x‖ ≤ 1/32) (hz : ‖a‖ ≤ 1/32)
    (hd : ‖kinetic x-a‖ ≤ (A^4)⁻¹) (hN : 0 < N)
    (g : SignalWindow (β/2) heatCost α ξ δ N)
    (hb : PhysicalBalance d (τ (-y)) a Y L₀ σ (N^(-(2*δ))))
    (l m : Fin 4) :
    |LinearFlow.Meter.cosine (LinearFlow.Meter.mean ν₀
      (tangentEntry (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) a Y a) +
        metricSymbol (σ • L₀)) l m| ≤ N^(-(2*δ))*σ/2 := by
  obtain ⟨hwin,hπ,_⟩ := w hn h p hl hy hr
  have hp := RealAxis.HeatSymbol.time_pos (-y)
  have hw := Real.sqrt_pos.mpr hp
  have ht : τ (-y) ≤ 1 := by
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
      (hy.le.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le) s.pos.le)))
  have hv : ∀ z, Decay.Prepared ((s.gridPhase (s.grid.firstFace y) x).V z)
      (Real.sqrt (τ (-y))) heatCost := by
    intro z
    rw [h.gridPhase_eq]
    intro ψ k hψ hk
    exact h.prior_prepared p.bound p.arc hw (Real.sq_sqrt hp.le).symm z hψ hk
  obtain ⟨d₀,he,⟨r⟩,hh⟩ := d.source_reads hwin.1 p.bound (hwin.2 h _ p.bound) (h.phase_potential _)
  have heq : d₀.corrected (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) a Y =
      d.marked (τ (-y)) a Y := by
    rw [Shot.Source.corrected,he]
    rfl
  obtain ⟨reader⟩ := r.marked_reader hh q₀ (h.kernelReader p.bound ha.origin) ha.origin
    (h.kernelReader p.bound hf) hf
  rw [heq] at reader
  obtain ⟨anchor⟩ := r.actual_reader hh (h.kernelReader p.bound ha.origin)
    ha.origin.compact (fun z => (ha.origin.solve z).2)
  have hc : StronglyMeasurable (s.gridPhase (s.grid.firstFace y) x).V := by
    rw [← h.phase_potential]
    exact s.potential_meas _ _
  have hmean := d₀.correct_signal hc rfl ha.origin q₀.integrable
  rw [heq] at hmean
  have ha₀ : Integrable (d.marked (τ (-y)) a Y) ν₀ := by
    rw [← heq]
    exact (q₀.sum anchor).integrable
  have ht₀ := hf.motion_trans ha.origin a (d.marked (τ (-y)) a Y)
  have he₀ : d.marked (τ (-y)) a Y =
      LinearFlow.Meter.moved (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) (kinetic x)
        (d.net (τ (-y)) a Y) a := by
    funext z
    simpa only [moved_self,RawMotion.net] using congrFun ht₀ z
  have hd' := hd.trans (inv_anti₀ (pow_pos hN 4) (pow_le_pow_left₀ hN.le hn 4))
  have hh' := g.compare hp ht hπ h.cube (h.principal_gridPhase _) hv ha.origin hx hz hd'
    (h.reaction_strong ha.origin) reader.strong reader.integrable ha₀ he₀ hs e l m
  rw [← hmean]
  have hi := hb l m
  refine le_trans (le_of_eq (congrArg (fun v : ℝ => |v|) ?_)) ((abs_add_le _ _).trans
    ((add_le_add hh' hi).trans_eq (by ring)))
  simp only [LinearFlow.Meter.cosine,Pi.add_apply,RawMotion.net]
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
