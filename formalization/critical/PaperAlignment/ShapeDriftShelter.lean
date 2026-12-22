import PaperAlignment.ShapeDriftEarly
import PaperAlignment.ShapeDriftRelief
import PaperAlignment.ShapeMovedShelter
import Critical.TransitArcGreenShelterAlarm

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeDriftShelterOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000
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
local notation "e" => torusOperatorMode 1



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
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise
local notation "restart₀" => installed_pair board.room board.fit board.small
  (upperValue board) (oldValue board)
local notation "μ₀" => Sensor.law (d₀) (j+1)
local notation "PT" => UnitTorus × UnitTorus
local notation "cell₀" => shapeCell board.room board.fit board.small
open Board Even

open Shot.Backheat Room Alarm.OffBall

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem drift_shelter_price {N A H : ℝ} (hn : 1 ≤ N) (ha : N ≤ A) (hh : 0 ≤ H) :
    (A^32)⁻¹*H ≤ N^(-15:ℝ)*(N⁻¹*H) := by
  have hp := zero_lt_one.trans_le hn
  have hp' := hp.trans_le ha
  have hr : N^(-15:ℝ) = (N^(15:ℕ))⁻¹ := by
    rw [Real.rpow_neg hp.le,←Real.rpow_natCast]
    norm_num
  rw [hr, ←mul_assoc, ←mul_inv, ←pow_succ]
  refine mul_le_mul_of_nonneg_right ?_ hh
  rw [inv_le_inv₀ (by positivity) (by positivity)]
  exact (pow_le_pow_left₀ hp.le ha 16).trans (pow_le_pow_right₀ (hn.trans ha) (by decide))

theorem drift_shelter_early (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (family : Family m)
    {J R : ℝ} (o : ℕ) (τ M : ℝ) :
    ∀ᶠ A in atTop, ∀ {C : ℝ} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {x : State}
    (board : Board (F.pinned r₀) (-A,x,0) A τ M), (-A,x,0) ∈ Plate β J A →
    Through ((F.pinned r₀).rolling A x) P (-A/100) (2*R) → board.Pulses →
    board.SafeCost → board.Certified →
    ∀ (h : Regime C A τ) (hg : 0 < x.2.1) (hq : x.2.1^2*A ≤ 64)
      {a b : ℝ} {Y : MatrixData}, |a| ≤ A → |b| ≤ A → ‖Y‖ ≤ A →
    ∀ (v : Bloc) {j : ℕ} (hj : j < Tangent.Radii.count A A τ),
      let z := h.geometry board.fit hg hq
      let p := z.budget h.ready
      let X := Match.ShapeSolve.test p a b Y v
      let H := p.W j*(Readings.size z.size v + peak p
        ((shapeSensor board.room board.fit board.small (upperValue board)).rows.series X))
      0 ≤ H → Tangent.Radii.radius A A τ j ≤ Tangent.Radii.radius A A τ (j+1) →
      (Tangent.Radii.radius A A τ (j+1))^2/(Tangent.Radii.radius A A τ j)^2 ≤ A^(1/10000:ℝ) →
      (Tangent.Radii.radius A A τ j)^2 ≤ A^o*(F.pinned r₀).startTime →
      ∀ μ ≤ board.pointLaw (j+1), μ.real Set.univ ≤ Real.exp (-A/80) →
      ∀ p : PT, Capped μ 128
        (fun z => Reading.report (board.site (j:=j+1) hj).positive
          (Move.current board (i:=j+1) (k:=j+1) hj hj X z) p) (A^(-15:ℝ)*(A⁻¹*H)) := by
  obtain ⟨d,hd⟩ := relay_supply W φ ψ m hb family.profiles (o+2) τ
  let D := 4+(o+2)+d
  filter_upwards [hd M,shelter_cut_price D,eventually_ge_atTop (2:ℝ),eventually_ge_atTop Reading.report_bound.choose,
    eventually_ge_atTop (3*(4/β^2)), eventually_ge_atTop q.setup.potential]
    with A ha ht hn h₁ h₂ h₃ C F rₛ x board hw hv hpu hsa hc hr hg hq a b Y ε₁ ε₂ ε₃ v j hj z p X H hH hl hu hτ
  let s := F.pinned rₛ
  obtain ⟨hleft,hright⟩ := board.opening_window hj hu hτ
  intro μ hμ hsize t
  have he' {i : ℕ} (hi : i ≤ j+1) (hji : j ≤ i)
      (hs : F.grid.t (level s A τ i+1) ≤ A^(o+2)*F.grid.t 0) :
      Capped ((shapeSensor board.room board.fit board.small (upperValue board)).law (j+1))
        256 (driftEntry board hj hi X t) (A^D*H) := by
    have hh := board.level_open (hi.trans hj)
    obtain ⟨hf,hu,hk⟩ := ha board hw hj (board.level_le (hi.trans hj) hji hr) hh hs hsa
      (fun i _ => hc i) hr hg hq ε₁ ε₂ ε₃ v (k:=j+1) le_rfl
    have hS : (board.site (hi.trans hj)).S ≤ A^(o+2)*s.startTime :=
      ((board.room.self_of_nhds).shot_after hh (s.scheduled board.fit board.small (hi.trans hj)).arc).trans
        (hs.trans_eq (congrArg (fun t => A^(o+2)*t) s.grid.start))
    have hle := (shapeSensor board.room board.fit board.small (upperValue board)).le (j+1)
    exact drift_short board hle (hi.trans hj) (k:=j+1) hj X hS hH h₁ h₂ h₃ hk
      (hu.mono_measure hle) (hf.mono_measure hle) t
  letI : IsFiniteMeasure (board.pointLaw (j+1)) := by unfold Board.pointLaw; infer_instance
  refine Capped.mono ?_ (drift_shelter_price board.fit.positive.le le_rfl hH)
  refine (relay_curtail (A:=A) ?_ hμ hsize).mono (ht hH)
  have he := he' (i:=j+1) le_rfl (Nat.le_succ j) hright
  rw [drift_measure board (i:=j+1) hj] at he
  exact he

theorem drift_shelter_late (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) {χ : ℝ} (hχ : 0 < χ) (D : ℕ) :
    ∀ᶠ A in atTop, ∀ {N θ M : ℝ} {w : Input} {F : ShapeGauges W φ ψ m B A} {rₛ : Shape}
      (d : Board (F.pinned rₛ) w N θ M) {j : ℕ} (hj : j < Tangent.Radii.count N A θ)
      {u c : ℝ} {X : Bloc} {H : ℝ}, d.DecisionSignals →
      (Tangent.Radii.radius N A θ (j+1))^2/(Tangent.Radii.radius N A θ j)^2 ≤ N^(1/10000:ℝ) →
      d.room.self_of_nhds.FrozenCells (level (F.pinned rₛ) N θ (j+1)) χ u → 256*(c+2)+1 ≤ u →
      0 ≤ H → A^62*(F.pinned rₛ).startTime ≤ (Tangent.Radii.radius N A θ j)^2 →
      DriftLocalRows d hj X (sensorRadius (F.pinned rₛ) (level (F.pinned rₛ) N θ j)) H c D →
      ∀ i ≤ j, Tangent.Radii.radius N A θ j ≤ A^17*Tangent.Radii.radius N A θ i →
      ∀ x : UnitTorus, ∀ μ ≤ d.pointLaw (j+1),
        let ρ := sensorRadius (F.pinned rₛ) (level (F.pinned rₛ) N θ j)
        let S := (d.room.self_of_nhds.safe (level (F.pinned rₛ) N θ (j+1))) \ d.shelter i (j+1) x
        (SensorBound (W:=W) (A:=A) ρ D c ((ν₀).restrict S) →
         SensorBound (W:=W) (A:=A) ρ D c μ) →
        ∀ p : PT, Capped μ 128
          (fun z => Reading.report (d.site (j:=j+1) hj).positive
            (Move.current d (i:=j+1) (k:=j+1) hj hj X z) p) (N^(-15:ℝ)*(N⁻¹*H)) := by
  filter_upwards [green_refresh_price q hχ D 19,green_fee D,eventually_ge_atTop (1/χ),
    eventually_ge_atTop (bufferPrice m (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) B)] with A hv hf ha hb
  intro N θ M w F rₛ d j hj u c X H hs ht hc hu hH hlate hrows i hi hr x μ hμ ρ S htransfer p
  let s := F.pinned rₛ
  have hk := (d.restart_level_open (k:=j+1) hj).le
  have he := d.raw_from_frozen hs hk hc
  obtain ⟨hl,hr'⟩ := d.shelter_radius hj hi ht hr ((div_le_iff₀' hχ).mp ha) hb hlate
  have hp := (hrows p).2
  rw [←driftEntry_upper d hj X p] at hp
  refine Capped.mono ?_ (drift_shelter_price d.fit.positive.le d.fit.low hH)
  refine hp.submeasure (κ:=greenRate D A) (A:=A) (H:=256*(c+2)) Measure.restrict_le_self
    hμ (htransfer ?_) ?_
  · intro y T hT
    have hm : MeasurableSet T := (rawInfo W _).le _ hT
    rw [Measure.real,Measure.restrict_apply hm,Set.inter_comm]
    change (ν₀).real (S ∩ T) ≤ _
    have hh := hv ((Nat.cast_le.mpr hk).trans s.grid.count) hu
      (show 0 ≤ (ν₀).real T from measureReal_nonneg)
    refine (d.shelter_conditional hj he x y hT hl hr').trans (hh.trans ?_)
    exact add_le_add (mul_le_mul_of_nonneg_right
      (div_le_self (Real.exp_pos _).le (by norm_num)) measureReal_nonneg)
      (div_le_self (Real.exp_pos _).le (by norm_num))
  refine (le_mul_of_one_le_left ?_ (by norm_num : (1:ℝ) ≤ 7^4)).trans (hf hH)
  have ha := s.pos
  unfold Even.fee
  positivity

end ShapeGauges
end Critical.Shield.Method.Vary
end
