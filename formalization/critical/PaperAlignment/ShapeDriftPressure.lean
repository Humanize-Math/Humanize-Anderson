import Critical.TransitArcGreenLate
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance instDriftPressureLocal : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 475000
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
open Even.Pieces
variable {n D : ℕ}
open Shot.Backheat Room Alarm.OffBall.Source
local notation "pair" => ((ℕ → Ω) × (ℕ → Ω))
local notation "site₀" => d.site (j:=j)
variable {D₁ : ℝ}
open Critical.Collar.Profile (layouts)

open Shot.Thermal
theorem shape_green_half_survey (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B : ℝ)
    (g : Green.Scheme β heatCost) (hC : 0 ≤ C) :
    ∀ᶠ N in atTop, ∀ {φ : UnitTorusMollifier}, Room.PlateEntries W φ m B J R C N →
      ∀ {A θ M : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
        Tangent.Radii.radius N A θ j ≤ Tangent.Radii.radius N A θ (j+1) →
        (Tangent.Radii.radius N A θ (j+1))^2/(Tangent.Radii.radius N A θ j)^2 ≤ N^(1/10000:ℝ) →
        ∀ x : UnitTorus, (Seed.product P : Measure (ℕ → Ω)).real (d.halfExcess hj g.κ x) ≤
          Real.exp (-(2*N^(1/8:ℝ))) := by
  filter_upwards [g.pressure_half_tail (μ:=(Seed.product P : Measure (ℕ → Ω))) hC,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100*Real.log 2)),
    eventually_ge_atTop (800:ℝ)] with N h hN hn
  intro φ hc A θ M w s d hp hv j hj hl hu x
  let a := d.site (j:=j+1) hj
  let b := d.site (j:=j) hj.le
  have hl' : b.S ≤ a.S := by
    dsimp only [a,b]
    rw [d.site_time,d.site_time]
    exact pow_le_pow_left₀ (d.fit.pos hj.le).le hl 2
  have hu' : a.S/b.S ≤ N^(1/10000:ℝ) := by
    dsimp only [a,b]
    rwa [d.site_time,d.site_time]
  have he := h (d.fit.low.trans hp.1) (d.fit.pos hj.le) (a:=a) (b:=b) (d.site_time hj.le)
    (d.green_slender hn hj).1 hl' hu'
    (d.green_entries hc hp hv hj.le hN _ (Nat.mul_pos (by decide : 0 < 2) (Green.orderAt_pos (s.pos.trans_le hp.1)))) x
  dsimp only [a] at he
  rw [d.screen_radius] at he
  exact he


theorem shape_green_local_pressure (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B : ℝ)
    (g : Green.Scheme β heatCost) (hC : 0 ≤ C) (hχ : 0 < χ) (D n : ℕ) :
    ∀ᶠ N in atTop, ∀ {φ : UnitTorusMollifier}, Room.PlateEntries W φ m B J R C N →
      ∀ {A θ M : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
        Tangent.Radii.radius N A θ j ≤ Tangent.Radii.radius N A θ (j+1) →
        (Tangent.Radii.radius N A θ (j+1))^2/(Tangent.Radii.radius N A θ j)^2 ≤ N^(1/10000:ℝ) →
        ∀ {ρ u c : ℝ}, d.DecisionSignals →
        d.room.self_of_nhds.FrozenCells (level s N θ j) χ u → 256*(c+2)+1 ≤ u →
        (∀ l < level s N θ j, s.grid.t (level s N θ j) ≤ A^n*s.grid.t (l+1) →
          max s.buffer ρ ≤ χ*Real.sqrt (s.grid.t (l+1))) →
        d.PressureStability hj g.κ ρ c n → d.LocalPressure hj g.κ ρ c D := by
  obtain ⟨A₀,hA⟩ := eventually_atTop.1 (green_refresh_price q hχ D n)
  filter_upwards [shape_green_half_survey (J:=J) (R:=R) W m B g hC,green_half_price D,
    eventually_ge_atTop A₀] with N h ht hn
  intro φ hc A θ M w s d hp hv j hj hl hu ρ u c hs hf hcu hr hd
  refine d.green_stable_test hj (fun x => (h hc d hp hv hj hl hu x).trans (ht d.fit)) ?_ hd
  intro y V hV
  have hk := (d.restart_level_open hj.le).le
  have ha := d.raw_from_frozen hs hk hf
  exact (d.room.self_of_nhds.conditional_quiet hk ha n y y hV hr).trans
    (hA A (hn.trans d.fit.low) ((Nat.cast_le.mpr hk).trans s.grid.count)
      hcu measureReal_nonneg)


theorem shape_pressure_from_columns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B : ℝ)
    (g : Green.Scheme β heatCost) (hD : 0 ≤ D₁) :
    ∀ᶠ N in atTop, ∀ {φ : UnitTorusMollifier}, ∀ {A θ M : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      A ≤ -w.1 → ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
        Tangent.Radii.radius N A θ j ≤ Tangent.Radii.radius N A θ (j+1) →
        (Tangent.Radii.radius N A θ (j+1))^2/(Tangent.Radii.radius N A θ j)^2 ≤ N^(1/10000:ℝ) →
        ∀ {ρ c : ℝ}, ρ + s.buffer ≤ Tangent.Radii.radius N A θ j/A^12 →
        s.startTime ≤ (Tangent.Radii.radius N A θ j/A^10)^2 →
        d.TestedColumns hj.le D₁ c → d.PressureStability hj g.κ ρ c 24 := by
  obtain ⟨J₀,hJ,hf⟩ := Green.distant_pair q.beta (by unfold heatCost; positivity : 0 ≤ heatCost)
  have hK := add_nonneg (localFee_nn D₁) hJ
  filter_upwards [g.shift_price hK,eventually_ge_atTop (800:ℝ),eventually_ge_atTop layouts.choose,
    eventually_ge_atTop (8*m.dependency),eventually_ge_atTop (8*m.d.φ.radius)]
    with N hn hn' hL hd hφ φ A θ M w s d hw j hj hl hu ρ c hr hτ hcol
  have ha : 16 ≤ A := by linarith only [hn',d.fit.low]
  have hπ : 2*Real.pi < A := by linarith only [ha,Real.pi_le_four]
  have h₁ := (d.green_slender hn' hj.le).1
  have h₂ := (d.green_slender hn' hj).1
  rw [d.screen_radius] at h₁ h₂
  apply d.pressure_of_kernel g hK hj hl h₂ (hn hu)
  intro x
  obtain ⟨E,hE,hp,he⟩ := hcol
  refine ⟨Prod.fst ⁻¹' E ∪ Prod.snd ⁻¹' E,?_,?_⟩
  · exact (Twin.both_exceptions (μ:=ν₀) (rawInfo W (Metric.closedBall x ρ)ᶜ).le hE).trans hp
  have hh := (d.room.self_of_nhds).compact_kernel (d.restart_level_open hj.le)
    (s.scheduled d.fit d.small hj.le).arc hw ha (hL.trans d.fit.low) hπ (hd.trans d.fit.low)
    (hφ.trans d.fit.low) (d.fit.pos hj.le) h₁ (d.site_time hj.le) hr hτ hD x
  have hd' := hf (d.site hj.le) (d.room.self_of_nhds).cube rfl
    (d.green_slender hn' hj.le) (d.green_prepared hj.le)
  filter_upwards [hh] with z hz h₀' h₁' h₂' p
  have hf' := hd' z.1 z.2 p
  dsimp only at hf'
  rw [d.screen_radius] at hf'
  exact Green.combine_fees d.fit.positive.le d.fit.low (d.fit.pos hj.le)
    (Arc.weight_pos (d.fit.pos hj.le) _ _) (localFee_nn _) hJ
    (hz h₁' h₂' (he _ (fun h => h₀' (Or.inl h))) (he _ (fun h => h₀' (Or.inr h))) p) hf'


theorem shape_green_discount (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B : ℝ) (hχ : 0 < χ) (D : ℕ) :
    ∀ᶠ A in atTop, ∀ {φ : UnitTorusMollifier}, ∀ {N θ M : ℝ} {w : Input} {s : Gauge W φ m B A}
      (d : Board s w N θ M) {j : ℕ} (hj : j < Tangent.Radii.count N A θ)
      {κ ρ u H c : ℝ}, d.DecisionSignals →
      (Tangent.Radii.radius N A θ (j+1))^2/(Tangent.Radii.radius N A θ j)^2 ≤ N^(1/10000:ℝ) →
      d.room.self_of_nhds.FrozenCells (level s N θ (j+1)) χ u → 256*(c+2)+1 ≤ u →
      (∀ l < level s N θ (j+1), s.grid.t (level s N θ (j+1)) ≤ A^1*s.grid.t (l+1) →
        max s.buffer ρ ≤ χ*Real.sqrt (s.grid.t (l+1))) →
      d.LocalPressure hj κ ρ c D → 0 ≤ H → ∀ p : PT, ∀ Y : (ℕ → Ω) → ℂ,
      GreenPieces W (d.pointLaw (j+1)) ρ Y (A^D*H) (Real.exp (c*A)*H) ((A^36)⁻¹*H) →
      Capped ((d.pointLaw (j+1)).restrict (d.greenFailure hj κ p)) 128 Y ((A^32)⁻¹*H) := by
  filter_upwards [green_window_price q hχ D,green_fee D] with A hv hf
  intro φ N θ M w s d j hj κ ρ u H c hs ht hc hu hr hP hH p Y hY
  obtain ⟨hl,he⟩ := hv ((Nat.cast_le.mpr
    (d.restart_level_open (k:=j+1) hj).le).trans s.grid.count)
  have he' := he hu
  refine hY.restrict (κ:=greenRate D A) (A:=A) (H:=256*(c+2)) Measure.restrict_le_self
    (d.greenFailure_meas hj κ p) ?_ ?_
  · intro y S hS
    refine (d.conditional_green_event hs hj ht hc hr p y hS (hP y S hS)).trans ?_
    unfold greenVolume at hl he'
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg) ?_
    · linarith only [hl]
    linarith only [he']
  refine (le_mul_of_one_le_left ?_ (by norm_num : (1:ℝ) ≤ 7^4)).trans (hf hH)
  have ha := s.pos
  unfold Even.fee
  positivity


end Board
end Gauge
end Critical.Shield.Method.Vary
