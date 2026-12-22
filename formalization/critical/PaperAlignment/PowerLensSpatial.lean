import PaperAlignment.PowerLensPrepared
import PaperAlignment.PowerLensPolynomial
import PaperAlignment.PowerLensStart
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensSpatialInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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
open Shot Alarm.Selection Tangent.Match
open private cover_both from PaperAlignment.PowerCrudeFreeFull

local notation "PT" => UnitTorus × UnitTorus

/-- Spatial decay on every fixed polynomial window. Both endpoint heat probes have
time δ exp(2y), and no conditioning on the safe event remains. -/
theorem T_supp_short_initial_separation {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1/100)
    (family : Family m) (hh : 103 < m.H) (hb : 0 < B) (hgap : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hc : RestartCover W φ m B K)
    {K₀ : ℝ} (hK : 6*(K₀+2) ≤ historyExponent m) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ f : ℕ, ∃ a : ℕ, ∀ᶠ N in atTop,
      ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {x : State}
      (d : Board s (-A,x,0) N θ M),
      Trajectory.Body.Safe β (2*J) A x → Through (s.sample x) P (-β*A) (2*R) →
      ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      Real.exp y ≤ (⌊A⌋₊:ℝ)^f * Tangent.Radii.radius N A θ 0 →
      ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
      ‖forward (Tangent.Radii.radius N A θ 0) x.2.1 X‖ ≤ H →
      ∀ u : PT,
        let V := d.shortRowEntry hδ (Nat.zero_le (Tangent.Radii.count N A θ)) X e.bound e.arc u
        ∀ v : ℝ, v * Real.exp y ≤ dist u.1 u.2 → 0 ≤ v →
        Bound ν₀ 128 V (A^a * Real.exp (-(ρ*v)) * H + Real.exp (-(K₀+4)*A) * H) := by
  obtain ⟨a⟩ := short_initial_lenses q hδ hu
  have hδ₁ : δ ≤ 1 := hu.trans (by norm_num)
  obtain ⟨r,hp⟩ := lens_start_prepared hδ₁ W φ m hb family.profiles a
  obtain ⟨g,hg⟩ := initial_prepared W φ m hb family.profiles
  have ht := FixedMass.talenti_sharp_sobolev_four
  refine ⟨a.γ / 2,half_pos a.pos,?_⟩
  filter_upwards [jump_safe family hh hb hgap hβ ht hc hK] with R hs
  filter_upwards [hs] with J hs
  intro f
  obtain ⟨c,hc'⟩ := lens_polynomial_cost a (f*2+4) ((f*2+4)*r)
  refine ⟨c,?_⟩
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hg 128 (by decide))
  filter_upwards [hs,jump_short_global_moments hδ W φ m B hh hδ₁,
    eventually_ge_atTop T,hc',hp 128 (by decide)] with N hs hg hT' hprice hp₀
  intro A θ M s x d hx hrun k hk y h₁ h₂ h₃ e X H hX u V v hd hv
  have H₀ := (norm_nonneg _).trans hX
  have hA := s.pos
  have hg' := (hT A (hT'.trans d.fit.low) d (neg_neg A) hx).1
  have hi := hp₀ d (neg_neg A) hx f hk y e h₁ h₂ h₃ X hX u hv hd
  have hf := (hg d (by dsimp;linarith only [hA]) hg' X hX
    (Nat.zero_le (Tangent.Radii.count N A θ)) e u).short _ (hs d hx hrun e)
  refine (cover_both (d.room.self_of_nhds.safe_meas e.bound) hi hf).mono
    (add_le_add (mul_le_mul_of_nonneg_right (hprice A d.fit.low v) H₀) (le_of_eq ?_))
  rw [mul_right_comm,←Real.exp_add]
  ring_nf

end Board
end Gauge
end Critical.Shield.Method.Vary
end
