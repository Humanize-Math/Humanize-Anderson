import PaperAlignment.PowerLensStart
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensSeedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2600000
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

/-- Uniform in every radius of a fixed initial polynomial window,
before the first motion. The event cost is for the unconditioned law. -/
theorem T_supp_short_initial {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1)
    (family : Family m) (hh : 103 < m.H) (hb : 0 < B) (hgap : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hc : RestartCover W φ m B K)
    (hK : 12 ≤ historyExponent m) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ f : ℕ, ∃ a : ℕ, ∀ᶠ N in atTop,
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
        Bound ν₀ 128 V (A^a*H) ∧
        ∀ v o : ℕ, ∀ {ι : Type} (I : Finset ι) (S : ι → Set (ℕ → Ω)), (I.card:ℝ) ≤ A^o →
          (∀ i ∈ I, MeasurableSet (S i) ∧ (ν₀).real (S i) ≤ ((A^(a+v+o))⁻¹)^128) →
          Bound ν₀ 64 ((⋃ i ∈ I, S i).indicator V) ((A^v)⁻¹*H) := by
  obtain ⟨r,hp⟩ := initial_prepared W φ m hb family.profiles
  have ht := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [jump_safe (K₀:=0) family hh hb hgap hβ ht hc
    (by norm_num;exact hK)] with R hs
  filter_upwards [hs] with J hs
  intro f
  let i := f*2+4
  let j := i*r
  refine ⟨i+j+6,?_⟩
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((hp 128 (by decide)).and (short_initial_price q δ i j))
  filter_upwards [hs,jump_short_global_moments hδ W φ m B hh hu,
    eventually_ge_atTop T] with N hs hg hT'
  intro A θ M s x d hx hrun k hk y h₁ h₂ h₃ e X H hX u V
  have H₀ := (norm_nonneg _).trans hX
  have hA := s.pos
  have ht₀ := hT A (hT'.trans d.fit.low)
  obtain ⟨hg',hprep⟩ := ht₀.1 d (neg_neg A) hx
  obtain ⟨Y,hY,hobs⟩ := hprep f
  let D := {z | ¬Cloud.RecentCells s.grid (fun r => d.room.self_of_nhds.mask r z)
      s.grid.k 0 (f*2+4)}
  have hobs' := hobs hk y e h₁ h₂ h₃ (D:=D) (n:=0) (fun z hz => not_not.mp hz)
  have he : (d.point e).S ≤ 1 := d.room.self_of_nhds.observation_time e.bound e.arc
  have hi := d.short_initial e hδ hu he hobs' X hX u hY
  have ht' := hs d hx hrun e
  rw [add_zero] at ht'
  have hf := (hg d (by dsimp;linarith only [hA]) hg' X hX
    (Nat.zero_le (Tangent.Radii.count N A θ)) e u).short _ ht'
  have hfin : Bound ν₀ 128 V (A^(i+j+6)*H) := by
    refine (cover_both (d.room.self_of_nhds.safe_meas e.bound) hi hf).mono ?_
    have he' : Real.exp ((historyExponent m+56)*A)*H *
        Real.exp (-((historyExponent m+60)*A)) ≤ H := by
      rw [mul_right_comm,←Real.exp_add]
      exact mul_le_of_le_one_left H₀ (Real.exp_le_one_iff.mpr (by linarith only [hA]))
    refine (add_le_add le_rfl he').trans ?_
    exact le_trans (le_of_eq (by unfold j i;ring)) (mul_le_mul_of_nonneg_right ht₀.2 H₀)
  exact ⟨hfin,fun v o {ι} I S hI he' => jump_rare_input hA H₀ hfin I S hI he'⟩


end Board
end Gauge
end Critical.Shield.Method.Vary
end
