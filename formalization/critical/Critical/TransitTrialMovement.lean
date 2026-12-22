import Critical.TransitTrialShelterSetup
import Critical.AnnulusFreeTrialMove
import Critical.TangentTrialReadings
import Critical.MeterTrialSlots
import Critical.TransitArcGreenShelterSupplied
import Critical.AnnulusFreeGradientTwinDone
import Critical.TangentQuarticSlope

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitTrialMovementFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1860000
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


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Shot.Backheat Room Even.Pieces


open FreeSum

/-- The two uses of the Green operator in a moving-cutoff row. -/
def LiveGreen (g : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2 * N ≤ 64) (a b : ℝ) : Prop :=
  let z := g.geometry d.fit hg hq
  let p := z.budget g.ready
  ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
    ∀ j, ∀ hj : j < p.J, let H := d.request p z.size x X j
      forward (r₀) p.g X ≠ 0 → 0 < H →
      d.GreenReadings X j H (greenChoice q).κ ∧
        ∀ y : PT, eLpNorm (d.transferError hj X y) 128 (d.pointLaw (j+1)) ≤ ENNReal.ofReal (reserve N H)

theorem SensorSetup.trial_movement {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ M in atTop, ∀ᶠ N in atTop, RareVolume N →
    ∀ {A C : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) →
      d.SafeCost → d.Certified → d.Pulses →
      ∀ (g : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ},
      |a| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      ((∀ k, ∀ hk : k ≤ Tangent.Radii.count N A θ, d.RowSource hk 3) →
        (∀ i, ∀ hi : i < Tangent.Radii.count N A θ, d.RowPanel hi) → d.LiveGreen g hg hq a b) →
      d.LiveTrialRoutes g hg hq a b := by
  have hd : DecisionJets W φ m B := sensor_jets W φ m B
  have hw := h.trial_shelter hcover hB family hT hh hδ hβ hg hd
  have hreading := h.trial_readings hB family hT hh hδ hβ hg
  have hv := stopped_survey W φ m hB family
    (by linarith only [h.large,historyExponent_nonneg m] : 0 ≤ u)
    hcover h.spatial h.restart hT hh hδ hβ hg
  have hsl := mid_power W φ m hB family K h.spatial_plus hT hh hδ hβ hg hd
    ((le_max_right _ _).trans h.width) h.localized
  have hp := h.paired_rows hcover hB family hT hh hδ hβ hg
  obtain ⟨c,_,hcol⟩ := uniform_128 W φ m B family.profiles
  filter_upwards [hw,hreading,hv,hsl,hp] with R hw hread hv hsl hp
  filter_upwards [hw,hread,hv,hsl,hp] with J hw hread hv hsl hp
  intro θ hθ ht
  obtain ⟨n,_,χ,_,hv⟩ := hv
  have hu : θ ≤ 1/100000000 := ht.trans (by norm_num)
  obtain ⟨T,hT'⟩ := eventually_atTop.1 (((hv 1).and (hsl hθ hu)).and (shelter_single q B θ Ω))
  filter_upwards [hp hθ (ht.trans (by norm_num)),eventually_ge_atTop (1:ℝ),
    trial_move W φ m hB family K h.localized hh hd c hθ hu] with M hp hM hmove
  obtain ⟨D,hshelter⟩ := hw θ M hθ ht
  filter_upwards [hp,hread hθ M,hmove,hshelter,eventually_ge_atTop T,hcol,
    retention W φ m B hh,green_remote_steps W φ m B M hθ (ht.trans (by norm_num)) hM,
    panel_from_patterns W φ m B M hθ (ht.trans (by norm_num)) hM]
    with N hp hread hmove hshield hN hscale hret hstep hpanel
  intro hvol A C w s d hP hS he hs hc hpulse g hg' hq a b ha hb hgreen x X j hj H hx hH y
  let z := g.geometry d.fit hg' hq
  let p := z.budget g.ready
  have hsig := d.sensor_signals
  have hline : d.SensorLine := ⟨fun _ hl => d.room.self_of_nhds.rate_sensor hl,
    fun l hl => d.room.self_of_nhds.contact_sensor hl.le (s.grid.arc_right l)⟩
  have hg₁ : ‖w.2.1.2.1‖ ≤ 1 := (matched_bounds g hg' hq ha hb d.fit.low).2.2
  obtain ⟨hrows,hpat⟩ := hp d hg'.le ((Real.le_norm_self _).trans hg₁) hP hS
  have hgreen := hgreen hrows (fun i hi => hpanel d hi hP g hg' (hpat i hi))
  refine ⟨?_,(hgreen x j hj hx hH).2 y⟩
  obtain ⟨⟨hv,hsl⟩,halarm⟩ := hT' A (hN.trans d.fit.low)
  have hw₀ : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hP.1
  have hfilt : d.FilteredAtEnd := ⟨Set.univ,by rw [Set.inter_univ]; exact he,permitted_univ m A P⟩
  have hrare := d.filtered_rate hfilt hsig (g.ready.large.trans d.fit.low)
    (hv d hsig hP hS (k:=Tangent.Radii.count N A θ) le_rfl).2
  have hshield := hshield d hsig hline hP hS hs hc hrows g hg' hq ha hb x hj
  have hact : d.room.self_of_nhds.Activation (level s N θ j) (Real.exp (-A/50)) := by
    rw [show -A/50 = -(1/50)*A by ring]
    exact hpulse hj.le
  have hal := halarm d g hj hact hshield
  have hD : d.physicalReadings.D j X ≤ H := by
    simpa only [pow_zero,one_mul] using d.nearby_charge g hg' hq x X hj.le
      (k:=j) (r:=0) (by omega) le_rfl
  have hr := hstep d hj hP hg' (hc j hj.le) (hret d hw₀ hg₁) hs hH.le hD
    (d.trial_request g hg' hq ha hb x hj.le) (d.trial_factor g hg' hq ha hb x hj.le hH.le) (hpat j hj)
  refine hmove hvol d hsig hP he hrare hs hc hg₁ hj g hg' hq ha hb x hH
    (hscale d hs hw₀ g hg' hq ha hb x hj.le) (hread d hP hg' hg₁ hS hs hc X j hj.le)
    (fun i _ _ => hsl d hP hS i) hact ?_ hshield hal.remote hr
    (fun hj' => d.rowDen_estimate hj' (hc j hj'.le)) (hpat j hj) y
  intro k hk
  have hi : k < p.J := by rw [←hk] at hj; exact (Nat.lt_succ_self _).trans hj
  have hh' : 0 < d.request p z.size x X k :=
    pos_of_mul_pos_right ((norm_pos_iff.mpr hx).trans_le
      (d.trial_request g hg' hq ha hb x hi.le)) (Real.exp_pos _).le
  refine (hgreen x k hi hx hh').1.raise (zero_le_one.trans g.ready.large) ?_
  simpa only [hk] using d.request_previous g hg' hq x X hi

end Board
end Gauge
end Critical.Shield.Method.Vary
