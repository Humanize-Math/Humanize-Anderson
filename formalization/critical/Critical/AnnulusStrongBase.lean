import Critical.AnnulusStrongChange

/-! Away from the clipped faces the initial tangent is again multiplication by a field. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularStrongBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 330000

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
local instance annularStrongSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularStrongBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}




def rawMap : (h.channels 0 0).signal →L[ℝ] Field :=
  w.2.1.2.1 • (Complex.ofRealCLM.compLeftContinuousCompact UnitTorus).comp
    (h.channels 0 0).signal.subtypeL

theorem rawMap_tape (hz : h.Accurate 0 z) : h.rawMap (h.tape 0 z 0) = h.raw z := by
  change w.2.1.2.1 • (Complex.ofRealCLM.compLeftContinuousCompact UnitTorus)
    (h.tape 0 z 0).val = _
  rw [hz 0]
  rfl

theorem raw_initial_chord (hz : h.Accurate 0 z) (ha : ∀ n, h.Accurate 0 (a n))
    (ch : Chord θ (fun n => h.tape 0 (a n)) (fun _ => h.tape 0 z)
      (h.tape 0 z) (h.combined π 0 d)) :
    Chord θ (fun n => h.raw (a n)) (fun _ => h.raw z)
      (h.raw z) (h.rawMap (h.combined π 0 d 0)) := by
  have ht := (h.rawMap.continuous.tendsto _).comp (tendsto_pi_nhds.mp ch.fst 0)
  rw [h.rawMap_tape hz] at ht
  have hh := (h.rawMap.continuous.tendsto _).comp (tendsto_pi_nhds.mp ch.vel 0)
  refine ⟨ch.ne,ht.congr fun n => h.rawMap_tape (ha n),tendsto_const_nhds,hh.congr fun n => ?_⟩
  change h.rawMap ((θ n)⁻¹ • (h.tape 0 (a n) 0-h.tape 0 z 0)) = _
  rw [map_smul,map_sub,h.rawMap_tape (ha n),h.rawMap_tape hz]

theorem initial_range {f : Field} (l : h.Leg 0 z θ a D) (hz : h.Dry z)
    (ch : Chord θ (fun n => h.raw (a n)) (fun _ => h.raw z) (h.raw z) f) :
    D = multiplication (-f) := by
  have he : Tendsto (fun n => (θ n)⁻¹ • (s.potentialAt 0 w (a n)-s.potentialAt 0 w z))
      atTop (𝓝 (multiplication (-f))) := by
    refine ((multiplication.continuous.tendsto _).comp ch.vel.neg).congr' ?_
    filter_upwards [ch.fst.norm.eventually (gt_mem_nhds hz)] with n hn
    rw [h.dry_value hn,h.dry_value hz,bare,bare,← map_sub,sub_sub_sub_cancel_left,
      ← map_smul]
    change multiplication (-((θ n)⁻¹ • (h.raw (a n)-h.raw z))) = _
    rw [← smul_neg,neg_sub]
  apply l.slope.unique
  intro u v
  have hc : Continuous (fun X : Operator => ⟪X u,v⟫_ℂ) :=
    (continuous_id.clm_apply continuous_const).inner continuous_const
  exact (hc.tendsto _).comp he

variable (π : ℕ → H →L[ℝ] RealTorusL2)

theorem initial_almost :
    ∀ᵐ z ∂ν₀, h.Dry z → ∀ d : H, h.jointRate π 0 z d ∈ Set.range multiplication := by
  have hp := (h.observed π (Nat.zero_le _)).and (h.accurate 0)
  filter_upwards [hp] with z hz
  intro hs d
  obtain ⟨θ,a,ht,ha,ch⟩ := restricted_path (h.shifts_tape 0) (h.measured_tape 0) hp
    (h.tape 0 z) (h.combined π 0 d)
  have l := h.leg (Nat.zero_le _) hz.1 (fun n => (ha n).1) ht ch
  exact ⟨_,(h.initial_range l hs (h.raw_initial_chord hz.2 (fun n => (ha n).2) ch)).symm⟩

theorem change_almost (hj : j<s.grid.k) :
    ∀ᵐ z ∂ν₀, h.Clean j z → ∀ d : H,
      ∃ q, h.jointRate π (j+1) z d = h.jointRate π j z d + s.update j q := by
  have hp : ∀ᵐ z ∂ν₀, h.Observed π hj.le z ∧
      h.Observed π (show j+1 ≤ s.grid.k from hj) z ∧ h.Accurate (j+1) z :=
    (h.observed π hj.le).and ((h.observed π (show j+1 ≤ s.grid.k from hj)).and (h.accurate (j+1)))
  filter_upwards [hp] with z hz
  intro hs d
  obtain ⟨θ,a,ht,ha,ch⟩ := restricted_path (h.shifts_tape (j+1)) (h.measured_tape (j+1)) hp
    (h.tape (j+1) z) (h.combined π (j+1) d)
  have h₁ := h.leg hj.le hz.1 (fun n => (ha n).1) ht (h.previous ch)
  have h₂ := h.leg (show j+1 ≤ s.grid.k from hj) hz.2.1 (fun n => (ha n).2.1) ht ch
  exact h₁.change hj h₂ hs (h.variable_auxiliary hz.2.2 (fun n => (ha n).2.2) ch)

end Room
end Gauge
end Critical.Shield.Method.Vary

