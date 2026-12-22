import PaperAlignment.ShapeMovedPulse
import Critical.TangentSlotNearExponent
import PaperAlignment.ShapeSolveCoord
import Critical.SpatialRestartRelayBudget

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedBudgetOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedBudgetSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedBudgetBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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
private theorem nearby_weight (p : Tangent.Budget) (ha : 1 ≤ A)
    (hg : 1 ≤ p.a) (hc : p.A ≤ A) (hj : j ≤ p.J) (hk : k ≤ j) :
    p.W k ≤ A^(j-k)*p.W j := by
  induction j with
  | zero =>
    have : k = 0 := by omega
    subst k
    simp
  | succ j ih =>
    rcases eq_or_lt_of_le hk with rfl|hk
    · simp
    have hu := p.weight j (Nat.le_of_succ_le hj)
    have hv := p.weight _ hj
    have he := (le_mul_of_one_le_left hu.le hg).trans ((p.force j hj).trans
      (mul_le_mul_of_nonneg_right hc hv.le))
    refine (ih (Nat.le_of_succ_le hj) (Nat.le_of_lt_succ hk)).trans ?_
    rw [show j+1-k=j-k+1 by omega,pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left he (pow_nonneg (zero_le_one.trans ha) _)

theorem nearby_charge (h : Regime C N τ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (x X : Bloc) (hj : j ≤ endIndex)
    {r : ℕ} (hi : j-r ≤ k) (hk : k ≤ j) :
    let z := h.geometry board.fit hg hq
    let p := z.budget h.ready
    (d₀).rows.D k X ≤ A^r * (p.W j*(Readings.size z.size x + peak p ((d₀).rows.series X))) := by
  intro z p
  have ha := board.fit.positive.le.trans board.fit.low
  have hu : p.A ≤ A := by
    refine le_trans (b:=N) ?_ board.fit.low
    exact (le_self_pow₀ p.large (by decide : 10 ≠ (0:ℕ))).trans
      (z.small.trans (Real.rpow_le_self_of_one_le board.fit.positive.le (by norm_num)))
  have ht := nearby_weight p ha z.factor hu hj hk
  have hw : p.W k ≤ A^r * p.W j :=
    ht.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (by omega)) (p.weight _ hj).le)
  have he := Blocks.le_peak (p := p) (s := (d₀).rows.series X) 0 (Nat.zero_le _)
  rw [p.origin,mul_one] at he
  have hp := ((d₀).nonnegative X 0 (Nat.zero_le _)).1.trans he
  have hl := Blocks.le_peak (p := p) (s := (d₀).rows.series X) k (hk.trans hj)
  have hz : 0 ≤ z.size := by
    change 0 ≤ w.2.1.2.1 * N^(-1/50:ℝ)
    have hn := zero_lt_one.trans_le h.ready.large
    positivity
  have hm : 0 ≤ Readings.size z.size x :=
    add_nonneg (mul_nonneg (abs_nonneg _) hz) (expense_nonneg _ _ _)
  refine hl.trans ?_
  rw [←mul_assoc,mul_comm (A^r*p.W j)]
  exact mul_le_mul (le_add_of_nonneg_left hm) hw (p.weight _ (hk.trans hj)).le (add_nonneg hm hp)


def RangeBudget (X : Bloc) (hj : j < endIndex) (H η : ℝ) (hk : k ≤ j) : Prop :=
  ∀ i, j-(pdepth τ 32+1) ≤ i → ∀ hik : i ≤ k,
  let hi := hik.trans (hk.trans hj.le)
  ∀ p : Ends, Capped ((ν₀).restrict ((stageRoom).safe (indices i))) 128
    (fun z => Reading.report (board.site hi).positive (current board hi (hk.trans hj.le) X z) p)
    (Real.exp (η*N^(τ/2))*H)


theorem relay_budget (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hh : 103 < m.H) (M c price : ℝ) (hp : 0 ≤ price) (hwide : c ≤ price + 16)
    (hτ : 0 < τ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ N in atTop, ∀ {A C J : ℝ} {w : Input} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape}
      (board : Board (F.pinned r₀) w N τ M),
      DecisionJets W (TwoLoop.Return.FinitePart.segment φ ψ r₀.val r₀.property) m B →
      board.DecisionSignals → w ∈ Plate β J A →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A τ),
      board.SafeCost → board.Certified →
      ∀ (h : Regime C N τ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64), w.2.1.2.1 ≤ 1 →
      ∀ x X : Bloc,
      let e := h.geometry board.fit hg hq
      let p := e.budget h.ready
      let d := shapeSensor board.room board.fit board.small (upperValue board)
      let H := p.W j*(Readings.size e.size x + peak p (d.rows.series X))
      Full board X 128 H c → Full board X 256 H c →
      ‖forward (Tangent.Radii.radius N A τ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
      X ≠ 0 → (∀ i, j-(pdepth τ 32+1) ≤ i → i ≤ j → board.PulseSlope i price) →
      ∀ {k}, j-(pdepth τ 32+1) ≤ k → ∀ hk : k ≤ j, RangeBudget board X hj H (κ/12000) hk := by
  let o := pdepth τ 32+1
  let L := historyExponent m+16
  obtain ⟨D,γ,hD,hγ,hy⟩ := Room.warm_legs q
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.mp
    ((shapeRetention W φ ψ m B hh).and ((shape_coord_small (W:=W) (B:=B) φ ψ m).and (eventual_price (4*(o+2)+3) 16)))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (800:ℝ),
    count_length τ,
    eventually_ge_atTop (4*max φ.radius ψ.radius),eventually_ge_atTop m.d.φ.radius,
    eventually_ge_atTop m.dependency,eventually_ge_atTop |M|,
    earlier_pulse_exponent hτ hκ o D,eventually_ge_atTop (c/γ),eventually_ge_atTop (L/γ)]
    with N hN hn hlen hφ hm hd hM hfee hc hL A C J w F r₀ board hjets hs hP j hj hsafe hcert
      h hg hq hw x X e p d H hv hu hX hx hE k _ hk
  unfold RangeBudget
  intro i hi₀ hik hi y
  have hi' := board.level_open hi
  have hl' : A/2 ≤ -w.1 := by linarith only [hP.1,(F.pinned r₀).pos]
  have hne : forward (Tangent.Radii.radius N A τ 0) w.2.1.2.1 X ≠ 0 := by
    intro he
    have hu := normalization_bound (F.pinned r₀).pos.le hx (show ‖forward (Tangent.Radii.radius N A τ 0) w.2.1.2.1 X‖ ≤ 0 by rw [he,norm_zero])
    rw [board.shapeFactor_eq X,Real.norm_eq_abs] at hu
    exact (not_le_of_gt (Shot.factor_pos _ _ _ _)) ((le_abs_self _).trans hu)
  obtain ⟨hr,hcoord,hA⟩ := h₀' A (hN.trans board.fit.low)
  have hU (z : ℕ → Ω) : ‖board.room.self_of_nhds.jointRate
      (coord ((F.pinned r₀).grid.firstFace (-Critical.Budget.a*A)+1)) (level (F.pinned r₀) N τ i) z‖ ≤ Real.exp (L*A) := by
    refine ((board.room.self_of_nhds.jointRate_bound
      (coord ((F.pinned r₀).grid.firstFace (-Critical.Budget.a*A)+1)) hi'.le z).trans
      (hcoord board.room.self_of_nhds hl' _ _ hi'.le)).trans ?_
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (by nlinarith only [q.beta,q.short,mul_le_mul_of_nonneg_left q.short q.beta.le])
  have hprev : ∀ b, i ≤ b → b ≤ j → d.rows.D b X ≤ A^o*H :=
    fun b hb' hb'' => nearby_charge board h hg hq x X hj.le (hi₀.trans hb') hb''
  have hcost (c : ℝ) (hc : c/γ ≤ N) : c*A ≤ γ*A^2 := by
    refine le_trans (mul_le_mul_of_nonneg_right ((div_le_iff₀' hγ).mp
      (hc.trans board.fit.low)) (F.pinned r₀).pos.le) ?_
    exact le_of_eq (by ring)
  obtain ⟨E,hme,he,hz⟩ := hE i hi₀ (hik.trans hk) hi y
  have hgain : board.room.self_of_nhds.data.g ≤ 1 :=
    (values board.room.self_of_nhds.pos w.2.1 board.room.self_of_nhds.inside).2.1.trans_le hw
  have hh' := live_estimate board (i:=i) (k:=k) (o:=o) hs hjets hsafe hcert hP (hr board hl' hgain)
    h (hk.trans hj.le) hik hi' (show 2*max φ.radius ψ.radius ≤ A by linarith only [hφ,board.fit.low,(F.pinned r₀).pos]) (hm.trans board.fit.low)
    (hd.trans board.fit.low) (by linarith only [hn,board.fit.low]) (hM.trans board.fit.low)
    ((Nat.cast_le.mpr (hk.trans hj.le)).trans (hlen board.fit)) hA y hγ hD
    (hy board.room.self_of_nhds hi'.le ((F.pinned r₀).scheduled board.fit board.small hi).arc
      (board.narrow hn hi le_rfl)) hv hX hne
    (fun b hb' hb'' => hprev b hb' (hb''.le.trans hk)) hU hu hp hwide
    (hcost _ hc) (hcost _ hL) hme he (Real.exp_pos _).le hz
  have h₁ := hprev i le_rfl (hik.trans hk)
  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hX) (Real.exp_pos _)
  have hA₁ : 1 ≤ A := by linarith only [board.fit.low,hn]
  exact hh'.mono ((add_le_add h₁ le_rfl).trans (hfee hA₁ board.fit.high hH))



end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end