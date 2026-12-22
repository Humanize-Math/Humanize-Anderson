import PaperAlignment.ShapeSolveCharge
import PaperAlignment.ShapeSolveAccount
import Critical.TangentThermalPreold
import Critical.TangentThermalPrecoarse
import Critical.TangentThermalReserve
import PaperAlignment.ShapeSolveContract
import Critical.TangentThermalLiving
import PaperAlignment.ShapeSolveEarlyWindow
import Critical.TangentThermalPreopening
import Critical.TangentThermalSeedPrices
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveReserveOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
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
local notation "endLevel" => F.grid.firstFace (-Critical.Budget.a*A)
local notation "scanScale" => normalization A (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))
local notation "μ₀" => Sensor.law (d₀) (j+1)

open Tangent.Even
local notation "v₀" => arcDirectionAt (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))

open Board
variable {k : ℕ}

variable {i l : ℕ} {D γ : ℝ}
open Even.Pieces Room
local notation "cost₀" => m.cost (Gauge.grid (stage)) (⌊A⌋₊:ℝ) i
local notation "blend" => Critical.TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)
local notation "π₀" => coord (endLevel+1)
local notation "H₀" => UnitTorusL2
open scoped ContinuousMap
local instance solveReserveSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solveReserveBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Shot.Thermal Shot.Backheat
open scoped Classical
open Shot
local notation "Z₀" => (ℕ → Ω)
local notation "Dᵣ" => UnitTorusDomain
local notation "sizeᵢ" => A^3*(rad i)

variable {o n r : ℕ} {L : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]
local notation "PT" => UnitTorus × UnitTorus
open Move
def currentAllowance (X : Bloc) (hj : j+1 < endIndex) (H : ℝ) :=
  ∀ {l : ℕ} (hl : l ≤ (stage).grid.k) {t : ℝ} (ht : t ∈ (stage).grid.arc l),
    t ∈ Icc (rtime (j+1)) (rtime (j+2)) →
    ∀ p : PT,
    Capped ((ν₀).restrict ((stageRoom).safe (level (stage) N τ j))) 128
      (current_stamp board (Nat.le_of_lt (Nat.lt_of_succ_lt hj)) X ((stageRoom).contact hl ht) p)
      (Cubic.Warm.reach N*H/(radiusTime t)^3/16)

theorem current_reserve (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, ∀ {A τ M C : ℝ} {w : Input} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} (board : Board (F.pinned r₀) w N τ M),
    τ ≤ 1/5000000000 → ∀ (h : Regime C N τ) (hg : 0 < w.2.1.2.1)
      (hq : w.2.1.2.1^2*N ≤ 64) (x X : Bloc) {j : ℕ} (hj : j+1 < Tangent.Radii.count N A τ),
        let z := h.geometry board.fit hg hq
        let p := z.budget h.ready
        currentAllowance board X hj (rowNeed board p z.size x X (j+1)) := by
  obtain ⟨D,hD,h⟩ := current_stamp_price W φ ψ m B q.beta
  filter_upwards [reach_cost (K:=D),eventually_ge_atTop (800:ℝ)] with N hu hN
  intro A τ M C w F r₀ board hk hr hg hq x X j hj z p l hl t ht he y
  obtain ⟨hv,hy⟩ := board.double_step hr hj he
  have hz := board.narrow hN hj he.2
  have hp := current_step board hr hg hq x X (Nat.lt_of_succ_lt hj)
  have hn := Alarm.Mass.pos t
  have hreq : 0 ≤ rowNeed board p z.size x X (j+1) := by
    have hh := hp
    exact nonneg_of_mul_nonneg_right ((rowPrice_nonnegative board (Nat.lt_of_succ_lt hj).le X).trans hh)
      (by have : 0 < N := by linarith
          positivity)
  have hi := (board.site (Nat.le_of_lt (Nat.lt_of_succ_lt hj))).positive
  refine (h board _ X hl ht hz hv y).mono ?_
  rw [div_right_comm,mul_div_right_comm (Cubic.Warm.reach N) (rowNeed board p z.size x X (j+1)) (16:ℝ)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (div_nonneg hn.le hi.le) hy 5) hD) hp (rowPrice_nonnegative board (Nat.lt_of_succ_lt hj).le X) (by positivity)
  refine hh.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hu hk) hreq

def currentMark (hi : i ≤ endIndex) (X : Bloc) (a : Contact (ℕ → Ω) β)
    (p : Ends) :=
  Move.traceEntry board hi hi X
    (fun z => Shot.returned a (board.site hi) z (Shot.markedSource a p.1))
    (fun z => Shot.returned a (board.site hi) z (Shot.markedSource a p.2))

theorem current_earlier (q : Plan β) :
    ∃ B₀ D γ : ℝ, 0 ≤ B₀ ∧ 0 < D ∧ 0 < γ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
      [Nonempty Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ ψ : UnitTorusMollifier} {m : Method q.setup}
      {N τ M A B : ℝ} {w : Input} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} (board : Board (F.pinned r₀) w N τ M)
      {i l : ℕ} (hi : i ≤ Tangent.Radii.count N A τ) (X : Bloc)
      {c H : ℝ}, Move.Full board X 128 H c → ReadySwitch (F.pinned r₀) → 1/β ≤ Real.exp A →
      2 ≤ A → level (F.pinned r₀) N τ i ≤ l → ∀ (hl : l ≤ (F.pinned r₀).grid.k) {t : ℝ} (ht : t ∈ (F.pinned r₀).grid.arc l),
      Alarm.Thermal.Slender t → A^2*Real.exp t ≤ 1 → 4*(board.site hi).S ≤ radiusTime t →
      ∀ p : Ends, ∀ {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ],
      μ ≤ (Seed.product P : Measure (ℕ → Ω)).restrict (board.room.self_of_nhds.safe (level (F.pinned r₀) N τ i)) →
      (∀ᵐ z ∂μ, board.absent hi l t p z) →
        let a := board.room.self_of_nhds.contact hl ht
        Capped μ 128 (currentMark board hi X a p)
          (B₀*A^10*(radiusTime t/(board.site hi).S)^5*rowPrice board hi X/radiusTime t^3 +
            crossFee A c D γ (board.site hi).S*H) := by
  obtain ⟨D,κ,γ,hD,hκ,hγ,h⟩ := Room.patched_legs q
  refine ⟨D^2*radialCost hκ,D,γ,mul_nonneg (sq_nonneg _) (radialCost_nn hκ),hD,hγ,?_⟩
  intro Ω _ _ _ P W φ ψ m N τ M A B w F r₀ board i l hi X c H hc hr hβ ha hil hl t ht hs hR hb
    p μ _ hμ hv a
  have hh : radiusTime t = a.S := by
    change radiusTime t = RealAxis.HeatSymbol.time (-t)
    rw [RealAxis.HeatSymbol.time,neg_neg]
    rfl
  have hf := h board.room.self_of_nhds hil hl ((F.pinned r₀).scheduled board.fit board.small hi).arc ht
    ha hs hR (hb.trans_eq hh)
  exact hc.transported hi hr hβ hD hκ hγ hμ hR
    (hv.mono fun z hz => hf z p.1 (hz p.1 (.inl rfl)))
    (hv.mono fun z hz => hf z p.2 (hz p.2 (.inr rfl)))

def currentOldPrices (c : ℝ) (r : ℕ) : Prop :=
  ∀ (h : Regime C N τ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64),
    ∀ x X : Bloc, ∀ {j : ℕ} (hj : j+2 ≤ endIndex) {i : ℕ} (hi : i ≤ j),
    j ≤ i+r →
    let z := h.geometry board.fit hg hq
    let P₀ := z.budget h.ready
    let H := rowNeed board P₀ z.size x X (j+1)
    Move.Full board X 128 H c → ∀ {l : ℕ} (hl : l ≤ (stage).grid.k), indices (j+1) ≤ l →
      ∀ {t : ℝ} (ht : t ∈ (stage).grid.arc l), t ∈ Icc (rtime (j+1)) (rtime (j+2)) →
      ∀ (p : Ends) {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ],
      μ ≤ (ν₀).restrict ((stageRoom).safe l) →
      let hi' : i ≤ endIndex := hi.trans (by omega)
      (∀ᵐ z ∂μ, board.absent hi' l t p z) →
      Capped μ 128 (currentMark board hi' X ((stageRoom).contact hl ht) p)
        (A^(oldPower r)*H/(radiusTime t)^3)

theorem current_old_prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B c : ℝ) :
    ∀ᶠ N in atTop, ∀ {A τ M C : ℝ} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {w : Input}
      (board : Board (F.pinned r₀) w N τ M) (r : ℕ), currentOldPrices board (C:=C) c r := by
  obtain ⟨B₀,D,γ,_,_,hγ,h⟩ := current_earlier q
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    ((shape_switch_ready W φ ψ m B).and ((cross_small hγ c D).and (thin_large.and
        (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β))))))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (800:ℝ),eventually_ge_atTop B₀]
    with N hn hn' hn''
  intro A τ M C F r₀ w board r hr hg hq x X j hj i hi hi' z p H hs l hl hu t ht h₁ u μ _ hμ hi₁ hv
  obtain ⟨h₂,h₃,h₄,hβ⟩ := h₀' A (hn.trans board.fit.low)
  have hh : t ≤ -A/100 := by
    have he := ((Real.le_log_iff_exp_le (board.fit.pos hj)).mp h₁.2).trans (board.fit.brackets hj).2
    exact (Real.exp_le_exp.mp he).trans (sub_le_self _
      (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj)) board.fit.width.le))
  have hl' : level (F.pinned r₀) N τ i ≤ l :=
    (board.level_le (Nat.le_of_succ_le hj) (Nat.le_succ_of_le hi) hr).trans hu
  have ha : 2 ≤ A := by linarith only [hn'.trans board.fit.low]
  obtain ⟨hs₁,hs₂⟩ := board.fee_ratio hr hj hi hi' h₁
  have he := h board hi₁ X hs (h₂ F r₀) hβ ha hl' hl ht (board.narrow hn' hj h₁.2) (h₄ hh) hs₁ u
    (hμ.trans (Measure.restrict_mono (Shot.later_safe board.room.self_of_nhds hl') le_rfl)) hv
  have hD := current_lag board hr hg hq x X (Nat.le_of_succ_le hj)
    (r:=r+1) (Nat.le_succ_of_le hi) (by omega)
  have hH : 0 ≤ H := nonneg_of_mul_nonneg_right ((rowPrice_nonnegative board hi₁ X).trans hD)
    (pow_pos (F.pinned r₀).pos (r+1))
  have ha₁ : radiusTime t ≤ 1 := pow_le_one₀ (Real.exp_pos _).le (board.narrow hn' hj h₁.2).1
  have hx := (F.pinned r₀).scheduled board.fit board.small hi₁
  have ht' : (board.site hi₁).S⁻¹ ≤ Real.exp A^6 := by
    change (RealAxis.HeatSymbol.time (-(Real.log (radius N A τ i))))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact ((h₂ F r₀).2.2 board.room.self_of_nhds hx.bound hx.arc).start
  exact he.mono (reduced_price (hn''.trans board.fit.low) ha (board.site hi₁).positive
    (Alarm.Mass.pos t) ha₁ hH (rowPrice_nonnegative board hi₁ X) hD (h₃ (board.site hi₁).positive ht') hs₂)


end ShapeGauges
end Critical.Shield.Method.Vary
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveStripOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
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
local notation "endLevel" => F.grid.firstFace (-Critical.Budget.a*A)
local notation "scanScale" => normalization A (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))
local notation "μ₀" => Sensor.law (d₀) (j+1)

open Tangent.Even
local notation "v₀" => arcDirectionAt (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))

open Board
variable {k : ℕ}

variable {i l : ℕ} {D γ : ℝ}
open Even.Pieces Room
local notation "cost₀" => m.cost (Gauge.grid (stage)) (⌊A⌋₊:ℝ) i
local notation "blend" => Critical.TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)
local notation "π₀" => coord (endLevel+1)
local notation "H₀" => UnitTorusL2
open scoped ContinuousMap
local instance solveStripSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solveStripBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Shot.Thermal Shot.Backheat
open scoped Classical
open Shot
local notation "Z₀" => (ℕ → Ω)
local notation "Dᵣ" => UnitTorusDomain
local notation "sizeᵢ" => A^3*(rad i)

variable {o n r : ℕ} {L : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]
local notation "PT" => UnitTorus × UnitTorus
open Move
theorem current_align (hi : i ≤ endIndex) (X : Bloc) (h : Regime C N τ)
    (hl : l ≤ F.grid.k) (hil : indices i ≤ l)
    (hf : Room.Strip (s:=stage) (indices i) l) :
    ∀ᵐ z ∂ν₀, z ∈ (stageRoom).safe l → ∀ x : UnitTorus, (stageRoom).Quiet l 1 x z →
      ∀ f : UnitTorusDomain, Screen.Supported f (testing (Room.saved (s:=stage) l) x) →
        (totalMotion board hi X l z - Move.force board hi hi X z) (f:H₀) = 0 := by
  filter_upwards [past_sum board hi X h hl hil] with z hz hs x hx f hu
  rw [←Move.live_supplied board,hz hs,ContinuousLinearMap.sum_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  exact (stageRoom).quiet_rate k z (v₀ X) (totalMotion board hi X k z) hu
    (Room.saved_quiet hf hx (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2)

variable {board}
theorem Move.Full.current_still (h : Move.Full board X 128 H c)
    (hi : i ≤ endIndex) (hl : l ≤ (stage).grid.k) {t : ℝ} (ht : t ∈ (stage).grid.arc l)
    (hr : ReadySwitch (stage)) (hβ : 1/β ≤ Real.exp A)
    (hp : (stageRoom).Port hl ht γ) (hn : Regime C N τ)
    (hil : indices i ≤ l) (hf : Room.Strip (s:=stage) (indices i) l)
    (p : Ends) (E : Set (ℕ → Ω))
    (he : ∀ z ∉ E, ∀ x, x = p.1 ∨ x = p.2 → (stageRoom).Quiet l 1 x z) :
    let a := (stageRoom).contact hl ht
    Capped ν₀ 8 (Eᶜ.indicator (kept board hi X hl ht p -
      ((stageRoom).safe l).indicator (current_stamp board hi X a p))) (stripAllowance A c γ*H) := by
  intro a
  let v := forward (rad 0) w.2.1.2.1 X
  have hs := (stage).scheduled board.fit board.small hi
  have hh := current_align board hi X hn hl hil hf
  obtain ⟨Y,hY,hy⟩ := h.supplied128 hi hl
  obtain ⟨Z,hZ,hz⟩ := h.supplied128 hi hs.bound
  change ∀ᵐ z ∂ν₀, ‖totalMotion board hi X (indices i) z‖ ≤ Z z at hz
  rw [Move.live_supplied board hi hi X] at hz
  let L := Real.exp (c*A)*H
  have hk : ‖Trajectory.Body.kinetic v.2.1‖ ≤ L :=
    (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans
      ((norm_fst_le v.2).trans ((norm_snd_le v).trans h.1)))
  have hp' : 0 ≤ L := (norm_nonneg _).trans hk
  let F' := fun z => L+(Y z+Z z)
  have hc : Bound ν₀ 8 F' (5*Real.exp (c*A)*H) :=
    ((Bound.constant (x:=L) (Real.norm_of_nonneg hp').le).add ((hY.add hZ (by decide)).limit (by decide : 8 ≤ 128))
      (by decide)).mono (by unfold L; linarith)
  rw [stripAllowance,mul_assoc _ (5*Real.exp (c*A))]
  refine hc.capped.weighted (by positivity) ?_
  filter_upwards [hh,hy,hz] with z h₁ h₂ h₃
  by_cases h : z ∈ E
  · rw [Set.indicator_of_not_mem (show z ∉ Eᶜ from fun h' => h' h),norm_zero]
    positivity
  have hx := he z h p.1 (.inl rfl)
  have hy' := he z h p.2 (.inr rfl)
  rw [Set.indicator_of_mem (Set.mem_compl h),Pi.sub_apply]
  by_cases h' : z ∈ (stageRoom).safe l
  · rw [Set.indicator_of_mem h']
    have hv := hp.stable hs.bound hs.arc hr hβ hil hf v.2.1 (Move.force board hi hi X)
      (totalMotion board hi X l) (Move.current board hi hi X) z (Move.current_eq board hi hi X z) p hx hy'
      (h₁ h' p.2 hy')
    simp only [kept_eq,shapeSlot,Set.indicator_of_mem h']
    exact hv.trans (mul_le_mul_of_nonneg_left
      ((add_le_add hk (add_le_add h₂ h₃)).trans (le_abs_self (F' z))) (by positivity))
  simp only [kept_eq,shapeSlot,Set.indicator_of_not_mem h',sub_zero,norm_zero]
  positivity

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem current_shorten_covered {f : (ℕ → Ω) → ℂ}
    (h : Capped ν₀ 16 f H) {E : Set (ℕ → Ω)} (he : MeasurableSet E) :
    Capped ν₀ 8 (E.indicator f) (H*((ν₀).real E)^(1/(8:ℝ)-1/16)) := by
  obtain ⟨F,hF,hf⟩ := h
  have hh := hF.shorten (by decide : 8 ≤ 16) (by decide) E
  simp only [Nat.cast_ofNat] at hh
  exact release_early ⟨F,hh,ae_mono Measure.restrict_le_self hf⟩ he le_rfl

theorem Move.Full.current_charge_strip (h : Move.Full board X 128 H c)
    (hj : i+1 < endIndex) (hl : l ≤ (stage).grid.k) {t : ℝ} (ht : t ∈ (stage).grid.arc l)
    (hr : ReadySwitch (stage)) (hβ : 1/β ≤ Real.exp A)
    (hp : (stageRoom).Port hl ht γ) (hn : Regime C N τ)
    (hil : indices i ≤ l) (hf : Room.Strip (s:=stage) (indices i) l)
    (p : Ends) (ha : currentAllowance board X hj H)
    (hs : t ∈ Icc (rtime (i+1)) (rtime (i+2)))
    (hw : (stageRoom).Few l 1 (Real.exp (-(1/100)*A)))
    (hb : ∀ {E : ℝ}, 0 ≤ E → E ≤ Real.exp (-(1/100)*A) →
      (Cubic.Warm.reach N*H/(radiusTime t)^3/16 + stripAllowance A c γ*H) +
        (Real.exp (A/2000)*H/(radiusTime t)^3)*E^(1/(8:ℝ)-1/16) ≤
          Cubic.Warm.reach N*H/(radiusTime t)^3/4)
    (hF : Capped ν₀ 16 (kept board (lagged hj) X hl ht p)
      (Real.exp (A/2000)*H/(radiusTime t)^3)) :
    Capped ν₀ 8 (kept board (lagged hj) X hl ht p)
      (Cubic.Warm.reach N*H/(radiusTime t)^3/4) := by
  have hi : i ≤ endIndex := by omega
  obtain ⟨E,hE,h₁,h₂⟩ := hw p
  have hh := h.current_still hi hl ht hr hβ hp hn hil hf p E h₂
  have hu := release_early ((ha hl ht hs p).mono_measure (Measure.restrict_mono
    (Shot.later_safe (stageRoom) hil) le_rfl)) ((stageRoom).safe_meas hl) (by decide : 8 ≤ 128)
  have he := current_shorten_covered hF hE
  refine ((hu.add hh (by decide)).split he (by decide) ?_).mono (hb measureReal_nonneg h₁)
  filter_upwards with z
  by_cases hz : z ∈ E
  · rw [Set.indicator_of_mem hz]
    exact le_add_of_nonneg_left (norm_nonneg _)
  rw [Set.indicator_of_not_mem hz,Set.indicator_of_mem (Set.mem_compl hz),Pi.sub_apply,
    add_sub_cancel,norm_zero,add_zero]

variable (board)
def RoughCurrent (X : Bloc) (hj : j+1 < endIndex) (H : ℝ) : Prop :=
  ∀ l, ∀ hl : l ∈ Set.Icc (indices (j+1)) (indices (j+2)), ∀ b, ∀ hx : b ∈ (stage).grid.arc l,
      b ∈ Set.Icc (rtime (j+1)) (rtime (j+2)) →
      let h₁ := hl.2.trans ((stage).scheduled board.fit board.small hj).bound
      ∀ p : Ends, Capped ν₀ 16 (kept board (lagged hj) X h₁ hx p)
        (Real.exp (A/2000)*H/(radiusTime b)^3)

def StripCurrent (X : Bloc) (hj : j+1 < endIndex) (H : ℝ) : Prop :=
  ∀ l, ∀ hl : l ∈ Set.Icc (indices (j+1)) (indices (j+2)), ∀ b, ∀ hx : b ∈ (stage).grid.arc l,
      b ∈ Set.Icc (rtime (j+1)) (rtime (j+2)) →
      let h₁ := hl.2.trans ((stage).scheduled board.fit board.small hj).bound
      ∀ p : Ends, Capped ν₀ 8 (kept board (lagged hj) X h₁ hx p)
        (Cubic.Warm.reach N*H/(radiusTime b)^3/4)

theorem current_living (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B c : ℝ) :
    ∀ᶠ N in atTop, ∀ {A τ M C : ℝ} {w : Input} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} (board : Board (F.pinned r₀) w N τ M),
    τ ≤ 1/5000000000 → board.Pulses → Regime C N τ →
    ∀ {i : ℕ} (hj : i+1 < Tangent.Radii.count N A τ) (X : Bloc) {H : ℝ}, 0 ≤ H →
      Move.Full board X 128 H c → currentAllowance board X hj H → RoughCurrent board X hj H → StripCurrent board X hj H := by
  obtain ⟨γ,hγ,hy⟩ := Room.open_port q
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    ((shape_switch_ready W φ ψ m B).and (hy.and ((strip_exception q.setup.loss.K).and
      ((strip_budget hγ c).and
        (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β)))))))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (800:ℝ)] with N hN hn
  intro A τ M C w F r₀ board he hp h i hj X H hh hs ha hw l hl t hx hu h₁ p
  obtain ⟨hr,hp',h₃,h₄,hβ⟩ := h₀' A (hN.trans board.fit.low)
  have hc := hp' board.room.self_of_nhds h₁ hx (hr F r₀) (board.narrow hn hj hu.2)
  have ht := board.interval_strip h hj he h₁ hx hu
  have hf := board.few_pulses hj hp hl.2 h₃
  have hi := (board.level_le hj.le (Nat.le_succ i) h).trans hl.1
  have h₂ : radiusTime t ≤ 1 := by
    have hu := board.room.self_of_nhds.observation_time h₁ hx
    change RealAxis.HeatSymbol.time (-t) ≤ 1 at hu
    rw [RealAxis.HeatSymbol.time,neg_neg] at hu
    exact hu
  exact hs.current_charge_strip hj h₁ hx (hr F r₀) hβ hc h hi ht p ha hu hf
    (fun hE hE' => h₄ board.fit.positive.le hE hE' hh (Alarm.Mass.pos t) h₂)
    (hw l hl t hx hu p)


end ShapeGauges
end Critical.Shield.Method.Vary
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveYoungOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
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
local notation "endLevel" => F.grid.firstFace (-Critical.Budget.a*A)
local notation "scanScale" => normalization A (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))
local notation "μ₀" => Sensor.law (d₀) (j+1)

open Tangent.Even
local notation "v₀" => arcDirectionAt (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))

open Board
variable {k : ℕ}

variable {i l : ℕ} {D γ : ℝ}
open Even.Pieces Room
local notation "cost₀" => m.cost (Gauge.grid (stage)) (⌊A⌋₊:ℝ) i
local notation "blend" => Critical.TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)
local notation "π₀" => coord (endLevel+1)
local notation "H₀" => UnitTorusL2
open scoped ContinuousMap
local instance solveYoungSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solveYoungBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Shot.Thermal Shot.Backheat
open scoped Classical
open Shot
local notation "Z₀" => (ℕ → Ω)
local notation "Dᵣ" => UnitTorusDomain
local notation "sizeᵢ" => A^3*(rad i)

variable {o n r : ℕ} {L : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]
local notation "PT" => UnitTorus × UnitTorus
open Move
variable {t : ℝ}

theorem young_split (X : Bloc) (hj : j ≤ endIndex)
    (hl : l ≤ F.grid.k) {t : ℝ} (ht : t ∈ F.grid.arc l) (p : Ends)
    {z : ℕ → Ω} (hz : z ∈ (stageRoom).safe l) :
    let a := (stageRoom).contact hl ht
    kept board hj X hl ht p z = seedMark N A τ w X a p z -
      Shot.changeJet a 0 (totalMotion board hj X l) p z := by
  intro a
  let v := forward (rad 0) w.2.1.2.1 X
  let E := totalMotion board hj X l
  let f := Shot.markedSource a p.1
  let g := Shot.markedSource a p.2
  rw [kept_eq,Set.indicator_of_mem hz]
  change -⟪a.G z f,kineticJet v.2.1 (Shot.lift a z g) + E z (a.G z g)⟫_ℂ = _
  unfold seedMark Shot.changeJet
  dsimp only [Pi.zero_apply]
  rw [Shot.entry,ContinuousLinearMap.zero_apply,add_zero,sub_zero,inner_add_right]
  unfold f g v E
  ring

def youngCost (q : Plan β) :=
  (4/β^2 * heatPeak^2)*8*(β+q.setup.potential+1)+2*(heatPeak/β)^2

theorem young_constant (q : Plan β) (d o : ℕ) :
    ∀ᶠ A in atTop, youngCost q * A^(o+d) ≤ Real.exp (A/2000) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(o+d):ℝ) (1/2000)
    (by norm_num)).const_mul (youngCost q)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))] with A ha
  rwa [Real.rpow_natCast,neg_mul,Real.exp_neg,← mul_assoc,←div_eq_mul_inv,
    div_le_one (Real.exp_pos _),show 1/2000*A=A/2000 by ring] at ha

theorem young_estimate (hk : k ≤ endIndex) (X : Bloc)
    (hl : l ≤ F.grid.k) {t : ℝ} (ht : t ∈ F.grid.arc l) (p : Ends)
    (hH : 0 ≤ H) {o d : ℕ}
    (hV : Capped ν₀ 256 (totalMotion board hk X l)
      (A^d*H/(stage).startTime+A^d*H/(stage).startTime))
    (hK : ‖kinetic (forward (rad 0) w.2.1.2.1 X).2.1‖ ≤ A^d*H)
    (hS : radiusTime t ≤ A^o * (stage).startTime)
    (hD : youngCost q * A^(o+d) ≤ Real.exp (A/2000)) :
    Capped ν₀ 16 (kept board hk X hl ht p) (Real.exp (A/2000)*H/(radiusTime t)^3) := by
  let a := (stageRoom).contact hl ht
  have hs : a.S = radiusTime t := by
    change RealAxis.HeatSymbol.time (-t) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    rfl
  have hu : a.S ≤ 1 := (stageRoom).observation_time hl ht
  have h₀ := (stage).startTime_pos
  have ha := board.fit.positive.le.trans board.fit.low
  have hpos := (stage).pos
  have h₁ := Alarm.Mass.pos t
  have hβ := q.beta
  let C₀ := (4/β^2*heatPeak^2)*8
  let C := C₀*(β+q.setup.potential+1)
  have hc : 0 ≤ C₀ := by unfold C₀; positivity
  have hv : 0 ≤ q.setup.potential := by linarith only [q.setup.bound]
  have hc' : 0 ≤ C := mul_nonneg hc (by positivity)
  have hs' : radiusTime t/(stage).startTime ≤ A^o := (div_le_iff₀ h₀).mpr hS
  have seed (z : ℕ → Ω) : ‖seedMark N A τ w X a p z‖ ≤ C*A^(o+d)*H/(radiusTime t)^3 := by
    have hm : ‖a.b.V z‖ ≤ q.setup.potential/(stage).startTime := (stageRoom).bounded hl (restore W z)
    have he := seed_propagate N A τ w X a p z hu hm (heat_source a hu)
    rw [hs] at he
    have h₃ : β+q.setup.potential/(stage).startTime*radiusTime t+1 ≤ (β+q.setup.potential+1)*A^o := by
      have hh := mul_le_mul_of_nonneg_left hs' hv
      have hh' : q.setup.potential/(stage).startTime*radiusTime t ≤ q.setup.potential*A^o := by
        rwa [div_mul_eq_mul_div,mul_div_assoc]
      linarith only [hh',mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=o) ha) (by positivity : 0 ≤ β+1)]
    refine he.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h₃ hc) hK (norm_nonneg _) (by positivity)).trans_eq
      (by unfold C; rw [pow_add]; ring)
  obtain ⟨Y,hY,hy⟩ := hV
  have hV' : Capped ν₀ 16 (totalMotion board hk X l)
      (A^d*H/(stage).startTime+A^d*H/(stage).startTime) := ⟨Y,hY.limit (by decide),hy⟩
  have hM := release_supply a hu (totalMotion board hk X l) p hV'
  let B₀ := C*A^(o+d)*H/(radiusTime t)^3
  have hB : 0 ≤ B₀ := by unfold B₀; positivity
  have hbound : Capped ν₀ 16 (seedMark N A τ w X a p) B₀ :=
    ⟨_,Bound.constant (x:=B₀) (Real.norm_of_nonneg hB).le,.of_forall seed⟩
  refine ((hbound.sub hM (by decide)).major ?_).mono ?_
  · filter_upwards with z
    by_cases hz : z ∈ (stageRoom).safe l
    · rw [young_split board X hk hl ht p hz]
    simp only [kept,Shot.keptMark,Set.indicator_of_not_mem hz,norm_zero,norm_nonneg]
  rw [hs]
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD hH) (by positivity))
  unfold B₀ youngCost
  change _ ≤ (C+2*(heatPeak/β)^2)*A^(o+d)*H/(radiusTime t)^3
  rw [add_mul,add_mul,add_div]
  refine add_le_add le_rfl ?_
  have h₃ := mul_le_mul_of_nonneg_left hs'
    (show 0 ≤ 2*(heatPeak/β)^2*A^d*H/(radiusTime t)^3 by positivity)
  rw [pow_add]
  convert h₃ using 1 <;> field_simp <;> ring

theorem young_bound (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (r : ℕ) (τ M : ℝ) :
    ∀ᶠ A in atTop, ∀ {N C J : ℝ} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {w : Input}
    (board : Board (F.pinned r₀) w N τ M), w ∈ Plate β J A →
      board.SafeCost → board.Certified →
    ∀ (h : Regime C N τ) (hg : 0 < w.2.1.2.1)
      (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ} {Y : MatrixData}, |a| ≤ A → |b| ≤ A → ‖Y‖ ≤ A →
    ∀ x : Bloc, ∀ {j}, ∀ hj : j+1 < Tangent.Radii.count N A τ, j < r →
      let z := h.geometry board.fit hg hq
      let p := z.budget h.ready
      let X := Match.ShapeSolve.test p a b Y x
      let H := p.W (j+1)*(Readings.size z.size x + peak p
        ((shapeSensor board.room board.fit board.small (upperValue board)).rows.series X))
      0 ≤ H →
      ∀ l, ∀ hl : l ∈ Set.Icc (level (F.pinned r₀) N τ (j+1)) (level (F.pinned r₀) N τ (j+2)),
      ∀ t, ∀ hx : t ∈ F.grid.arc l, t ∈ Set.Icc (Real.log (Tangent.Radii.radius N A τ (j+1)))
        (Real.log (Tangent.Radii.radius N A τ (j+2))) →
      let h₁ := hl.2.trans ((F.pinned r₀).scheduled board.fit board.small hj).bound
      ∀ p : Ends, Capped ν₀ 16 (kept board (lagged hj) X h₁ hx p)
        (Real.exp (A/2000)*H/(radiusTime t)^3) := by
  let o := initialWidth r
  obtain ⟨d,h⟩ := relay_supply W φ ψ m hB hp o τ
  filter_upwards [h M,young_constant q d o,eventually_ge_atTop (Room.startFactor B)]
    with A hs hb hR N C J F r₀ w board hw hsafe hc hr hg hq a b Y ha hv hY x j hj hj' z p X H hH
      l hl t hx hu h₁ u
  let s := F.pinned r₀
  have he := hl.2.trans_lt (board.level_open hj)
  have he' := board.early_interval hr hj hj' hR hl.2 hx hu
  obtain ⟨hfed,hinput,hK⟩ := hs board hw hj hl.1 he he' hsafe (fun i _ => hc i) hr hg hq ha hv hY x
    ((Nat.sub_le (j+1) 1).trans (Nat.le_succ _))
  have hbound : radiusTime t ≤ A^o*s.startTime := by
    change s.grid.t (l+1) ≤ _ at he'
    rw [s.grid.start] at he'
    have hR : RealAxis.HeatSymbol.time (-t) ≤
        RealAxis.HeatSymbol.time (-(s.grid.logPoint (l+1))) := by
      rw [RealAxis.HeatSymbol.time,RealAxis.HeatSymbol.time,neg_neg,neg_neg]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hx.2) 2
    rw [s.grid.logPoint_time,min_eq_left he,RealAxis.HeatSymbol.time,neg_neg] at hR
    exact hR.trans he'
  exact young_estimate board (lagged hj) X h₁ hx u hH (hinput.add hfed (by decide)) hK hbound hb

end ShapeGauges
end Critical.Shield.Method.Vary
end
