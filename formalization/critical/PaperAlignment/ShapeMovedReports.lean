import PaperAlignment.ShapeMovedGap
import PaperAlignment.ShapeMovedCare
import PaperAlignment.ShapeMovedAcross
import PaperAlignment.ShapeSolveRelayProfile
import PaperAlignment.ShapeSolveDualPlate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedReportsOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4



variable {σ g H M R : ℝ} {X : Bloc}

open Tangent.Match.ShapeSolve Tangent.Radii
variable {τ c : ℝ} {board₀ : Sensor ν₀ N A τ}
local notation "rad" => Tangent.Radii.radius N A τ
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => F.grid.firstFace (rtime i))
local notation "history" => shapeRecords h (rad 0) X

open Cubic.Warm
open Board (Reachable ReadySwitch)
variable {C M' J R' : ℝ} (board : Board (F.pinned r₀) w N τ M)
local notation "stage" => (F.pinned r₀)
local notation "stageRoom" => board.room.self_of_nhds



variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] Room.dual

open Match.ShapeSolve
open Board (PointRoom)
open Tangent.Match
local notation "d₀" => shapeSensor board.room board.fit board.small (upperValue board)
local notation "j₀" => F.grid.firstFace (-Critical.Budget.a*A)


namespace Move
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise ContinuousMap
open Board
open Tangent.Even Even.Pieces
variable {k i : ℕ} {K : ℝ}
local notation "endLevel" => Seed.Mesh.firstFace (Gauge.grid (F.pinned r₀)) (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A τ j
local notation "lag" => lattice N A τ (j+1)
local notation "L₁" => annulus N τ
local notation "C₁" => FreeSum.Cell (ord)
local notation "PT" => UnitTorus × UnitTorus
local notation "rₓ" => Tangent.Radii.radius N A τ 0
local notation "restart₀" => installed_pair board.room board.fit board.small
  (upperValue board) (oldValue board)
local notation "μ₀" => Sensor.law (d₀) (j+1)
local notation "site" => shapeCell board.room board.fit board.small
local instance movedReportsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedReportsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Shot.Thermal Shot.Backheat Room
open Trajectory (direction)
open TwoLoop.Return.Difference
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {l n r o : ℕ} {L : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]
local notation "π₀" => coord (endLevel+1)
local notation "Dᵣ" => UnitTorusDomain
local notation "ρ₀" => TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)

open Shot
theorem reports (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (family : Alarm.Family m)
    (hh : 103 < m.H) (K₀ : ℝ) (hτ : 0 < τ) :
    ∀ᶠ M in atTop, ∀ᶠ A in atTop, ∀ {C J : ℝ} {w : Input}
      {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} (d : Board (F.pinned r₀) w A τ M),
      w ∈ Plate β J A →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count A A τ), d.SafeCost → d.Certified →
      ∀ (h : Regime C A τ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2 * A ≤ 64),
      w.2.1.2.1 ≤ 1 →
      ∀ {K c : ℝ} {D : ℕ}, DriftWork d K D c h hg hq →
      ∀ a b Y, |a| ≤ A → |b| ≤ A → ‖Y‖ ≤ A →
      let z := h.geometry d.fit hg hq
      let p := z.budget h.ready
      let g := w.2.1.2.1
      let dₛ := shapeSensor d.room d.fit d.small (upperValue d)
      Centered dₛ.rows (Real.exp A) (K*(g^2)^2) (K/200*g^2) a b Y →
      dₛ.Initial p z.size a b Y →
      ∀ x : Bloc, let X := Match.ShapeSolve.test p a b Y x
      let H := p.W j*(Readings.size z.size x + peak p (dₛ.rows.series X))
      Full d X 128 H (historyExponent m+52) → Full d X 256 H (historyExponent m+52) →
      ‖forward (Tangent.Radii.radius A A τ 0) g X‖ ≤ Real.exp (13*A)*H →
      X ≠ 0 → 0 < H → (∀ i, d.PulseSlope i (frozenExponent q m.H K₀)) →
      d.room.self_of_nhds.Activation (level (F.pinned r₀) A τ j) (Real.exp (-A/50)) →
      NearReports d hj X H ∧ TightReports d hj X H ∧ OffAxis d hj X H := by
  let c := historyExponent m+52
  obtain ⟨o,ho,hprofile⟩ := ShapeGauges.relay_profile W φ ψ m hb family.profiles τ
  obtain ⟨u⟩ := Room.pulse_lens_charges q
  obtain ⟨v⟩ := Room.pulse_initial_lenses q
  filter_upwards [eventually_ge_atTop (relayWidth u),eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (relayThreshold v.γ o)] with M hM hM' hm₀
  have hc : c ≤ frozenExponent q m.H K₀ + 16 := by
    unfold c
    linarith only [frozenExponent_history m K₀]
  filter_upwards [hprofile M,
    paired_reports W φ ψ m hb u v hM (zero_lt_one.trans_le hM') hτ c o ho hm₀,
    off_axis (B:=B) W φ ψ m u v hM (zero_lt_one.trans_le hM') hτ c o ho hm₀,
    relay_budget W φ ψ m B hh M c (frozenExponent q m.H K₀) (frozenExponent_nonneg m K₀)
      hc hτ u.hκ,shelter_single q B τ Ω]
    with A hp hr hfar hb₀ hs₀ C J w F r₀ d hw j hj hsafe hcert h hg hq hg' K c' D hwork
      a b Y h₁ h₂ h₃ z p g dₛ hcen hi x X H h128 h256 hvel hx hH hpulse hact
  have hd : DecisionJets W (TwoLoop.Return.FinitePart.segment φ ψ r₀.val r₀.property) m B := sensor_jets W (TwoLoop.Return.FinitePart.segment φ ψ r₀.val r₀.property) m B
  have hs : d.DecisionSignals := d.sensor_signals
  have hb₁ := hb₀ d hd hs hw hj hsafe hcert h hg hq hg' x X h128 h256 hvel hx
    (fun i _ _ => hpulse i) (k:=j) (Nat.sub_le _ _) le_rfl
  have hl : j ≤ pdepth τ 32 → relayWindow d X hj.le H (A^o) := by
    intro hj'
    have ht := Real.log_le_log (d.fit.pos hj.le) (d.fit.site_le h (Nat.le_succ j) hj)
    have he := hp d hw (l:=level (F.pinned r₀) A τ j) hj hj'
      ⟨le_rfl, d.level_le hj (Nat.le_succ j) h⟩ ((F.pinned r₀).scheduled d.fit d.small hj.le).arc
      ht hsafe (fun i _ hi => hcert i hi) h hg hq h₁ h₂ h₃ x
    rw [Real.exp_log (d.fit.pos hj.le), ←d.site_time hj.le] at he
    exact ⟨fun z => he.2.1 (restore W z), he.2.2.1, he.2.2.2⟩
  obtain ⟨hprev,hpair⟩ := care_prior d h hg hq hwork a b Y hcen hi x hj hvel hx
  have hr' := hr d hd hs hw h hj hH h128 hact hl hb₁ hprev hpair
  have hal : RemoteAlarm d hj X H := fun hj₀ i hi hi' hrad p _ _ =>
    hs₀ d h hj hact hpair hj₀ i hi hi' hrad p.1 p
  exact ⟨fun t i p h₁ h₂ => (hr' t i p ⟨h₁,h₂⟩).1,
    fun t i p h₁ h₂ => (hr' t i p ⟨h₁,h₂⟩).2,
    hfar d hd hs hw h hj hH h128 hact hl hb₁ hprev hal⟩

end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end
