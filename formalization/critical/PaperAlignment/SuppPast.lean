import PaperAlignment.SuppBoard
import PaperAlignment.SuppEntry

/-! The earlier-boundary replacement used in T:supp, in the
unconditional L^128 norm of the admissibly gated physical entry. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance suppPastFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces Room
local notation "rad" => Tangent.Radii.radius N A θ


def pastCharge (m : Method q.setup) (K : ℝ) := 2*(pastExponent m K+1)+1

theorem earlier_piece (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (hl : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K) (hcover : RestartCover W φ m B K)
    (hh : 103 < m.H) (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ M₀ : ℝ, ∀ v o : ℕ, ∀ᶠ N in atTop,
    ∀ {A θ M C : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      |M| ≤ M₀ → Regime C N θ → w ∈ Plate β J A → ‖w.2.1.2.1‖ ≤ 1 →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) R →
      ∀ (X : TangentV) {H : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
        scaling w A (Tangent.Radii.radius N A θ 0) X ≤ Real.exp (13*A)*H →
      ∀ {k} (hk : k ≤ Tangent.Radii.count N A θ) {t : ℝ} (a : s.Shot t),
        -A ≤ t → t ≤ -A/100 → (∀ i < k, Tangent.Radii.radius N A θ i ≤ Real.exp t) →
      ∀ x : PT,
        let Z := d.rowEntry hk X a.bound a.arc x
        let S := d.room.self_of_nhds.safe (s.grid.firstFace t)
        LocalPieces W 128 1 v o A (16*A^2*Real.exp t) (pastCharge m K)
          (pastSize ((ν₀).restrict S) 128 A H Z) (S.indicator Z) := by
  obtain ⟨γ,hγ,c,hc,hloc⟩ := paper_crude_locality W φ m B family (by decide : 0 < 128)
  filter_upwards [past_safe W φ m hB family hcover hh hδ hβ hg] with R hR
  filter_upwards [hR] with J hJ
  intro M₀ v o
  obtain ⟨T,hT⟩ := eventually_atTop.1 (single_error v o)
  filter_upwards [hJ,past_bound W φ m B hl,hloc M₀,eventually_ge_atTop T,
    eventually_ge_atTop ((c+2)/γ),eventually_ge_atTop (4:ℝ)] with N hsafe hb hl hn hN h₄
  intro A θ M C s w d hM g hw hv hy X H hf hs k hk t a ht ha hi x Z S
  have he : s.grid.firstFace t < s.grid.k := by
    refine lt_of_le_of_ne a.bound fun he => ?_
    have hu : s.grid.logPoint (s.grid.firstFace t) ≤ t := a.arc.1
    rw [he,show s.grid.logPoint s.grid.k = -β*A from final_radius (s.sample 0)] at hu
    linarith only [hu,ha,s.pos,mul_le_mul_of_nonneg_right hβ s.pos.le]
  have hH : 0 < H := pos_of_mul_pos_right
    (lt_of_lt_of_le (Shot.factor_pos A (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X) hs) (Real.exp_pos _).le
  obtain ⟨Y,hY,he'⟩ := hl d hM g hw hv X hf hs hk he a.arc ht hi x (16*A^2) le_rfl
  have he'' := he' 128 (by decide)
  have he''' : Real.exp (c*A-γ*(16*A^2))*H ≤ Real.exp (-2*A)*H := by
    have hu := (div_le_iff₀ hγ).mp (hN.trans d.fit.low)
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hH.le
    linarith only [mul_le_mul_of_nonneg_right hu s.pos.le,mul_nonneg hγ.le (sq_nonneg A)]
  exact single_entry (d.room.self_of_nhds.safe_meas a.bound) (by decide) (h₄.trans d.fit.low)
    hH hY (hb d hw hv X hf hs hk a.bound a.arc x) (he''.mono he''')
    (hsafe d hw hy a ha) (hT A (hn.trans d.fit.low))

#print axioms earlier_piece
end Board
end Gauge
end Critical.Shield.Method.Vary
