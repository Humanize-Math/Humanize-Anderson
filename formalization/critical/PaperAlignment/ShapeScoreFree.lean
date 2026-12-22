import Critical.TransitLevelFree
import PaperAlignment.ShapeScoreRooms
import PaperAlignment.ShapeScoreCore
import PaperAlignment.ShapeSweepClip

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeLevelFreeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 510000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

variable {D' ζ V E : ℝ}

local notation "Input" => ℝ × State × State
namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

variable {f : ℝ → ℝ} {a : ℝ}




local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

open TwoLoop.Return.FinitePart (segment)

theorem segment_free_levels {ψ : UnitTorusMollifier} {D₁ : ℝ} (hd : crudePrice m + 2 ≤ D₁)
    (hc : ∃ T : ℝ, ∀ i : Cutoff, T ≤ i.length → i.strength ≤ 2*Real.pi →
    ∀ {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1),
      (normalProduct (Seed.product P) : Measure ((ℕ → Ω) × ℝ)).real
        (changed (segment φ ψ h hh) (Seed.copy W 0) (B/2) i) ≤ Real.exp (-(D₁+1)*i.length))
    (hcore : ∀ᶠ H in atTop, ∀ J : ℝ, ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0:ℝ) 1),
      Core W (segment φ ψ t₀ ht₀) m B J H N)
    (J R : ℝ) :
    ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0:ℝ) 1),
      ∀ (s : Gauge W (segment φ ψ t₀ ht₀) m B N) {x : State} {u : ℝ},
      Trajectory.Body.Safe β J N x → Interior (s.sample x) P R u → s.FreeLevel x := by
  obtain ⟨H,hH,hr⟩ := (hcore.and (eventually_ge_atTop R)).exists
  obtain ⟨T,ht⟩ := hc
  filter_upwards [hH J,joint_interior_rooms W m B J R,eventually_ge_atTop T,
    eventually_ge_atTop |q.setup.loss.K|] with N hN hn hT hk
  intro t₀ ht₀ s x u hx hi

  refine ⟨hn s hx hi,fun p hy => interior_exclusion (hN ht₀) hr s hx hi p hy,?_⟩
  intro y p hy h
  refine h.safe_price p.bound hk ?_ (interior_exclusion (hN ht₀) hr s hx hi p hy h)
  have he : N ≤ h.data.i.length := (neg_neg N).ge.trans_eq (record_length h.pos x).symm
  have hh := ht h.data.i (hT.trans he) h.data.size.strength ht₀
  refine hh.trans (Real.exp_le_exp.mpr ?_)
  refine (mul_le_mul_of_nonneg_right (show -(D₁+1) ≤ -(crudePrice m + 3) by linarith)
    h.data.i.length_pos.le).trans ?_
  exact mul_le_mul_of_nonpos_left he (by linarith only [crudePrice_ge m,abs_nonneg m.badRate])

end Gauge
end Critical.Shield.Method.Vary
