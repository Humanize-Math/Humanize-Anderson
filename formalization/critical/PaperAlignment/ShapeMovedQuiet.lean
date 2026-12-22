import PaperAlignment.ShapeMovedFull
import Critical.SpatialRestartRelayDiff
import Critical.SpatialRestartRelayMark
import Critical.SpatialRestartRelayMix

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedQuietOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedQuietSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedQuietBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Shot.Thermal Shot.Backheat Room
open Trajectory (direction)
open TwoLoop.Return.Difference
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {l n r o : ℕ} {L : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]
local notation "π₀" => coord (endLevel+1)
local notation "Dᵣ" => UnitTorusDomain
local notation "ρ₀" => segment φ ψ (Subtype.val r₀) (Subtype.property r₀)

open Shot

def force (_hi : i ≤ endIndex) (hk : k ≤ endIndex) (X : Bloc) :=
  totalMotion board hk X (indices i)

theorem live_supplied (hi : i ≤ endIndex) (hk : k ≤ endIndex) (X : Bloc) :
    totalMotion board hk X (indices i) = force board hi hk X := rfl

theorem live_force (a : Full board X 128 H c) (hi : i ≤ endIndex) (hk : k ≤ endIndex) :
    Capped ν₀ 128 (force board hi hk X) (2*(Real.exp (c*A)*H)) :=
  a.supplied128 hk ((stage).scheduled board.fit board.small hi).bound

def traceEntry (hi : i ≤ endIndex) (hk : k ≤ endIndex) (X : Bloc)
    (P₁ P₂ : (ℕ → Ω) → H₀) (z : ℕ → Ω) :=
  (((board.site hi).base^2:ℝ):ℂ)*⟪P₁ z,current board hi hk X z (P₂ z)⟫_ℂ

def reportDelta (hk : k ≤ endIndex) (hj : j ≤ endIndex) (X : Bloc) (p : Ends) (z : Z₀ × Z₀) :=
  Reading.report (board.site hk).positive (current board hk hj X z.1) p -
  Reading.report (board.site hk).positive (current board hk hj X z.2) p

theorem near_quiet (hd : DecisionJets W (ρ₀) m B) (hs : board.DecisionSignals)
    (hi : i ≤ l) (hl : l ≤ (stage).grid.k) (hk : k ≤ endIndex) (X : Bloc)
    (x : UnitTorus) (R : ℝ) :
    ∀ᵐ z ∂ν₀, z ∈ (stageRoom).safe l → Rest (stageRoom) i l x R z →
      ∀ u : UnitTorusDomain, Screen.Supported u (testing R x) →
        (stage).potentialAt l w z (u:H₀) = (stage).potentialAt i w z (u:H₀) ∧
        totalMotion board hk X l z (u:H₀) = totalMotion board hk X i z (u:H₀) := by
  let v := arcDirectionAt (rₓ) w.2.1.2.1 X
  have hc : ∀ᵐ z ∂ν₀, ∀ j < l, (stageRoom).FrozenClean j z → ∀ e : D₀,
      (stageRoom).frozenNoise (π₀) (j+1) z e = (stageRoom).frozenNoise (π₀) j z e +
        (stage).update j ((stageRoom).incidence (π₀) j z e) :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj =>
      (stageRoom).incidence_step (π₀) (hj.trans_le hl)
  filter_upwards [hc] with z hc
  intro hz' hr u hu
  have hg := (stageRoom).frozenSafe_good (k:=l) (z:=z) (by rwa [hs.safe hl])
  have hstep (j : ℕ) (hj : j ∈ Finset.Ico i l) :
      (stage).potentialAt (j+1) w z (u:H₀) = (stage).potentialAt j w z (u:H₀) ∧
      totalMotion board hk X (j+1) z (u:H₀) = totalMotion board hk X j z (u:H₀) := by
    have hu' := (Finset.mem_Ico.mp hj).2
    have hh := hu'.trans_le hl
    have hh' : j+1 ≤ (stage).grid.k := hh
    have h₁ := quiet_insert (stage) j ((stageRoom).mask j z) hu (hr j hj)
    have h₂ := (stageRoom).quiet_rate j z v (inputJet (stageRoom) (rₓ) X j z) hu (hr j hj)
    let e := (shapeMotion board hk X).perturb.average volume z
    have h₃ := hc j hu' (hg.2 j hu') e
    have h₄ := quiet_insert (stage) j ((stageRoom).incidence (π₀) j z e) hu (fun y hy =>
      (stageRoom).incidence_silent (π₀) j z e y (by rw [←hs.mask hh];exact hr j hj y hy))
    rw [(hd (stageRoom) hh').2.2,(hd (stageRoom) hh.le).2.2] at h₃
    constructor
    · rw [(stageRoom).evolve j z,ContinuousLinearMap.add_apply,h₁,add_zero]
    have hn : (shapeMotion board hk X).response (j+1) z (u:H₀) =
        (shapeMotion board hk X).response j z (u:H₀) := by
      change ((stageRoom).jointRate (π₀) (j+1) z e) (u:H₀) = ((stageRoom).jointRate (π₀) j z e) (u:H₀)
      rw [h₃,ContinuousLinearMap.add_apply,h₄,add_zero]
    have hv : inputJet (stageRoom) (rₓ) X (j+1) z (u:H₀) = inputJet (stageRoom) (rₓ) X j z (u:H₀) := by
      simp only [inputJet,Room.velocity,ContinuousLinearMap.add_apply]
      exact add_eq_left.mpr h₂
    change (inputJet (stageRoom) (rₓ) X (j+1) z + normalization A (rₓ) w.2.1.2.1 X •
      (shapeMotion board hk X).response (j+1) z : Op) (u:H₀) =
      (inputJet (stageRoom) (rₓ) X j z + normalization A (rₓ) w.2.1.2.1 X •
        (shapeMotion board hk X).response j z : Op) (u:H₀)
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,hv,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,hn]
  have hmain (j : ℕ) (hj : i ≤ j) (ht : j ≤ l) :
      (stage).potentialAt j w z (u:H₀) = (stage).potentialAt i w z (u:H₀) ∧
      totalMotion board hk X j z (u:H₀) = totalMotion board hk X i z (u:H₀) := by
    induction j, hj using Nat.le_induction with
    | base => exact ⟨rfl,rfl⟩
    | succ k h₁ ih =>
      have h₂ := hstep k (Finset.mem_Ico.mpr ⟨h₁,ht⟩)
      have h₃ := ih (Nat.le_of_succ_le ht)
      exact ⟨h₂.1.trans h₃.1,h₂.2.trans h₃.2⟩
  exact hmain l hi le_rfl

theorem relay_change (hd : DecisionJets W (ρ₀) m B) (hs : board.DecisionSignals)
    {ν : Measure (ℕ → Ω)} (hi : i ≤ endIndex) (hk : k ≤ endIndex)
    (hv : Full board X 128 H c)
    (hil : indices i ≤ l)
    (hl : l ≤ (stage).grid.k) {t : ℝ} (ht : t ∈ (stage).grid.arc l) (p : Ends)
    {T γ : ℝ}
    (hp : ∀ z x, WarmLeg ((stageRoom).contact hl ht) z x A T γ)
    (hν : ν ≤ ν₀)
    (hr : ∀ᵐ z ∂ν, z ∈ (stageRoom).safe l ∧
      Rest (stageRoom) (indices i) l p.2 (A^2*Real.exp t) z) :
    let a := (stageRoom).contact hl ht
    Capped ν 128 (pulseChange a (force board hi hk X) (totalMotion board hk X l) p)
      ((T/a.S)^2*Real.exp (-(γ*A^2))*(4*Real.exp (c*A)*H)) := by
  intro a
  obtain ⟨Y,hY,hy⟩ := (hv.supplied128 hk hl).sub (live_force board hv hi hk) (by decide)
  have hc : 0 ≤ (T/a.S)^2*Real.exp (-(γ*A^2)) := by positivity
  have hb : 4*Real.exp (c*A)*H = 2*(Real.exp (c*A)*H) + 2*(Real.exp (c*A)*H) := by ring
  rw [hb]
  refine ((hY.capped.mono_measure hν).weighted hc ?_)
  filter_upwards [hr,ae_mono hν hy,ae_mono hν
      (near_quiet board hd hs hil hl hk X p.2 (A^2*Real.exp t))] with z hz hyz hf
  let D := totalMotion board hk X l z - force board hi hk X z
  obtain ⟨v,hv',he⟩ := (hp z p.2).2
  have ha : ((stageRoom).contact hl ht).S = (Real.exp t)^2 := by
    change Real.exp (- -t)^2 = _
    rw [neg_neg]
  rw [ha,Real.sqrt_sq (Real.exp_pos _).le] at hv'
  have he₁ : D (v:H₀) = 0 := by
    unfold D
    rw [ContinuousLinearMap.sub_apply,←live_supplied board,(hf hz.1 hz.2 v hv').2,sub_self]
  have hD : ‖D‖ ≤ ‖Y z‖ :=
    hyz.trans (by rw [Real.norm_eq_abs]; exact le_abs_self _)
  have he₂ := D.le_opNorm (a.G z (normalPulse a p.2)-(v:H₀))
  rw [map_sub,he₁,sub_zero] at he₂
  unfold pulseChange
  have h₁ := (hp z p.1).1
  refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ((mul_le_mul h₁
    (he₂.trans (mul_le_mul hD he (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)
      ((norm_nonneg _).trans h₁)).trans_eq ?_)
  unfold a
  ring

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem abstract_restart (a b : Contact Z₀ β) (z : Z₀)
    (he : a.b.ref.D = b.b.ref.D) (v : State) (V U P T L : Op)
    (hV : P = Shot.sandwich a z v V)
    (hU : T = Shot.sandwich b z v U) (hL : L = V) (x y : H₀) :
    (((a.base^2:ℝ):ℂ)*⟪x,P y⟫_ℂ) =
      (((b.base^2:ℝ):ℂ)*⟪returned a b z x,T (returned a b z y)⟫_ℂ) -
      ⟪a.G z x,(L-U) (a.G z y)⟫_ℂ := by
  rw [hV,hU,hL]
  exact Shot.restart a b z he v V U x y

theorem relay_regroup (hi : i ≤ endIndex) (hk : k ≤ endIndex)
    (hj : j ≤ endIndex) (X : Bloc) (p : Ends) (z : Z₀) :
    let a := board.site hk
    let b := board.site hi
    let f := fun x z => returned a b z (normalPulse a x)
    (((a.base^2:ℝ):ℂ)*⟪normalPulse a p.1,current board hk hj X z (normalPulse a p.2)⟫_ℂ) =
      traceEntry board hi hj X (f p.1) (f p.2) z -
      pulseChange a (force board hi hj X) (totalMotion board hj X (indices k)) p z := by
  intro a b f
  have h₀₀ : a.a = b.a := by unfold a b Board.site Room.contact; rfl
  have he : a.b.ref.D = b.b.ref.D :=
    a.principal.trans ((congrArg RealAxis.HeatSymbol.D h₀₀).trans b.principal.symm)
  dsimp only [traceEntry,pulseChange,f]
  exact abstract_restart a b z he (forward (rₓ) w.2.1.2.1 X).2.1
    (force board hk hj X z) (force board hi hj X z) (current board hk hj X z)
    (current board hi hj X z) (totalMotion board hj X (indices k) z)
    (current_eq board hk hj X z) (current_eq board hi hj X z)
    (congrFun (live_supplied board hk hj X) z) (normalPulse a p.1) (normalPulse a p.2)


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedReturnOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
  {Fₛ : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (Fₛ.pinned r₀).Shot y)

local notation "k₀" => Fₛ.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (Fₛ.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (Fₛ.pinned r₀).Room u)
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
local notation "indices" => (fun i => Fₛ.grid.firstFace (rtime i))
local notation "history" => shapeRecords h (rad 0) X

open Cubic.Warm
open Board (Reachable ReadySwitch)
variable {C M' J R' : ℝ} (board : Board (Fₛ.pinned r₀) w N τ M)
local notation "stage" => (Fₛ.pinned r₀)
local notation "stageRoom" => board.room.self_of_nhds



variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] Room.dual

open Match.ShapeSolve
open Board (PointRoom)
open Tangent.Match
local notation "d₀" => shapeSensor board.room board.fit board.small (upperValue board)
local notation "j₀" => Fₛ.grid.firstFace (-Critical.Budget.a*A)


namespace Move
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise ContinuousMap
open Board
open Tangent.Even Even.Pieces
variable {k i : ℕ} {K : ℝ}
local notation "endLevel" => Seed.Mesh.firstFace (Gauge.grid (Fₛ.pinned r₀)) (-Critical.Budget.a*A)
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
local instance movedReturnSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedReturnBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Shot.Thermal Shot.Backheat Room
open Trajectory (direction)
open TwoLoop.Return.Difference
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {l n r o : ℕ} {L : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]
local notation "π₀" => coord (endLevel+1)
local notation "Dᵣ" => UnitTorusDomain
local notation "ρ₀" => segment φ ψ (Subtype.val r₀) (Subtype.property r₀)

open Shot

section
variable {board} {ν : Measure (ℕ → Ω)}

theorem Full.live_charge (h : Full board X 128 H c)
    (hi : i ≤ endIndex) (hk : k ≤ endIndex) :
    ∃ Y : (ℕ → Ω) → ℝ, Bound ν₀ 128 Y (3*Real.exp (c*A)*H) ∧
      ∀ᵐ z ∂ν₀, ‖Trajectory.Body.kinetic (forward (rₓ) w.2.1.2.1 X).2.1‖ +
        ‖force board hi hk X z‖ ≤ Y z := by
  let v := forward (rₓ) w.2.1.2.1 X
  let L := Real.exp (c*A)*H
  have hh : ‖Trajectory.Body.kinetic v.2.1‖ ≤ L :=
    (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans
      ((norm_fst_le v.2).trans ((norm_snd_le v).trans h.1)))
  have hp := (norm_nonneg _).trans hh
  obtain ⟨Y,hY,hy⟩ := live_force board h hi hk
  refine ⟨fun z => L+Y z,((Bound.constant (x:=L) (Real.norm_of_nonneg hp).le).add hY
    (by decide)).mono (by unfold L;linarith),?_⟩
  filter_upwards [hy] with z hz
  exact add_le_add hh hz

theorem Full.live_dist (h : Full board X 128 H c)
    (hi : i ≤ endIndex) (hk : k ≤ endIndex) (hr : ReadySwitch (stage)) (hβ : 1/β ≤ Real.exp A)
    {D γ : ℝ} (hg : 0 < γ) (hν : ν ≤ ν₀)
    {F G F' G' : (ℕ → Ω) → H₀}
    (hF : ∀ᵐ z ∂ν, ‖F' z‖ ≤ D*A/(board.site hi).S^2 ∧
      ‖F z-F' z‖ ≤ D*A/(board.site hi).S^2*Real.exp (-(γ*A^2)))
    (hG : ∀ᵐ z ∂ν, ‖G' z‖ ≤ D*A/(board.site hi).S^2 ∧
      ‖G z-G' z‖ ≤ D*A/(board.site hi).S^2*Real.exp (-(γ*A^2))) :
    Capped ν 128 (fun z => traceEntry board hi hk X F G z - traceEntry board hi hk X F' G' z)
      (crossFee A c D γ (board.site hi).S*H) := by
  let b := board.site hi
  let v := forward (rₓ) w.2.1.2.1 X
  have hs := (stage).scheduled board.fit board.small hi
  have hp := hr.2.2 (stageRoom) hs.bound hs.arc
  have ht : b.S⁻¹ ≤ Real.exp A^6 := by
    change (RealAxis.HeatSymbol.time (-(rtime i)))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact hp.start
  obtain ⟨Y,hY,hy⟩ := h.live_charge hi hk
  rw [crossFee,mul_assoc _ (3*Real.exp (c*A))]
  refine (hY.capped.mono_measure hν).weighted (by positivity) ?_
  filter_upwards [hF,hG,ae_mono hν hy] with z hf hj hz
  have hu : ‖b.G z‖ ≤ Real.exp A :=
    (b.solve z).choose_spec.2.trans ((div_le_div_of_nonneg_right
      ((stageRoom).observation_time hs.bound hs.arc) q.beta.le).trans hβ)
  refine (Shot.patch_bridge b z v.2.1 (force board hi hk X z) (current board hi hk X z)
    (current_eq board hi hk X z) hf.1 hj.1 hf.2 hj.2
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    (Real.one_le_exp_iff.mpr (stage).pos.le) hu (hp.bare z) ht hz).trans ?_
  rw [Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)


end

theorem relay_trace (hi : i ≤ endIndex) (hk : k ≤ endIndex)
    {r κ Y T : ℝ} {Q : Set Z₀}
    (h₁ : MeasurePreserving Prod.fst μ ν₀)
    (h₂ : MeasurePreserving Prod.snd μ ν₀)
    (hb : MeasurableSet Q)
    (hrow : HeatRows ((ν₀).restrict Q) (current board hi hk X) (board.site hi).positive Y)
    {x y : UnitTorus}
    (hc : ∀ u : Ends, dist u.1 x + dist u.2 y < R/1000 →
      Capped (μ.restrict (Q ×ˢ Q)) 128 (fun z =>
        Reading.report (board.site hi).positive (current board hi hk X z.1) u -
          Reading.report (board.site hi).positive (current board hi hk X z.2) u)
        (quietRate κ R r*Y))
    (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (hT : 0 ≤ T)
    {F G : Z₀ → H₀} 
    (hF : ∀ z, LocalLeg (warm_pos (board.site hi).positive) (F z) x r κ (T/(board.site hi).S^2))
    (hG : ∀ z, LocalLeg (warm_pos (board.site hi).positive) (G z) y r κ (T/(board.site hi).S^2))
    (hF' : ∀ᵐ z ∂μ.restrict (Q ×ˢ Q), LocalLeg
      (warm_pos (board.site hi).positive) (F z.1 - F z.2) x r κ (T/(board.site hi).S^2 * quietRate κ R r))
    (hG' : ∀ᵐ z ∂μ.restrict (Q ×ˢ Q), LocalLeg
      (warm_pos (board.site hi).positive) (G z.1 - G z.2) y r κ (T/(board.site hi).S^2 * quietRate κ R r)) :
    Capped (μ.restrict (Q ×ˢ Q)) 128
      (fun z => traceEntry board hi hk X F G z.1 - traceEntry board hi hk X F G z.2)
      (2*legCost hκ T r (board.site hi).S Y R) := by
  let b := board.site hi
  have hp := b.positive
  have h₁' := hrow.lift (T:=Q ×ˢ Q) h₁ hb (fun _ hz => hz.1)
  have h₂' := hrow.lift (T:=Q ×ˢ Q) h₂ hb (fun _ hz => hz.2)
  have hq := h₁'.transferred (F:=fun z => F z.1) (G:=fun z => G z.1)
    (F':=fun z => F z.2) (G':=fun z => G z.2) h₂' (fun u hz => by
      have hB : quietRate κ R r*Y ≤ quietRate κ R r*(Y+Y) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hrow.nonneg)
        (quietRate_pos κ R r).le
      refine ((hc u hz).mono hB).major (.of_forall fun z => ?_)
      simp only [Reading.report,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
        inner_sub_right,mul_sub,le_refl]) hκ hr hu (div_nonneg hT (sq_nonneg _))
    (.of_forall fun z => hF z.1) (.of_forall fun z => hG z.2) hF' hG'
  have he : b.base^2 ≤ b.S^2 := by
    apply pow_le_pow_left₀ b.base_pos.le
    rw [b.base_eq]
    linarith only [Real.add_one_le_exp (-b.S)]
  simp only [← mul_sub] at hq
  unfold traceEntry
  simp only [← mul_sub]
  exact (scale_result hp he hq).mono (legCost_two hp hr hκ T Y R).le


theorem relay_approx (hd : DecisionJets W (ρ₀) m B) (hs : board.DecisionSignals)
    (hi : i ≤ endIndex) (hk : k ≤ endIndex) (hj : j ≤ endIndex)
    (hv : Full board X 128 H c)
    (hr : ReadySwitch (stage)) (hβ : 1/β ≤ Real.exp A)
    (hil : indices i ≤ indices k) (p : Ends)
    {Q : Set Z₀} (hQ : MeasurableSet Q)
    (hsafe : Q ⊆ (stageRoom).safe (indices k))
    (hrest : ∀ z ∈ Q, ∀ x ∈ ({p.1,p.2}:Set UnitTorus),
       Rest (stageRoom) (indices i) (indices k) x (A^2*rad k) z)
    (hu : rad k ≤ 1) {D T γ ε L κ : ℝ}
    (hD : 0 ≤ D) (hg : 0 < γ) (hL : 0 ≤ L) (hκ : 0 < κ)
    (hp : ∀ z x, WarmLeg (board.site hk) z x A T ε)
    (hf : ∀ x z, LocalLeg (warm_pos (board.site hi).positive)
      (chilled (board.site hk) (board.site hi) x z) x (rad k) κ (L/(board.site hi).S^2))
    (hpatch : ∀ {x z}, Rest (stageRoom) (indices i) (indices k) x (A^2*rad k) z →
      let a := board.site hk
      let b := board.site hi
      ‖returned a b z (normalPulse a x) - chilled a b x z‖ ≤
        D*A/b.S^2*Real.exp (-(γ*A^2))) :
    let a := board.site hk
    let b := board.site hi
    let g := traceEntry board hi hj X (chilled a b p.1) (chilled a b p.2)
    Capped ((ν₀).restrict Q) 128 (fun z =>
      Reading.report a.positive (current board hk hj X z) p - ((a.S^3:ℝ):ℂ)*g z)
      (liveError A c H (D+L) γ T ε b.S ((rad k)^2)) := by
  intro a b g
  let f := fun x z => returned a b z (normalPulse a x)
  have hm : (ν₀).restrict Q ≤ ν₀ := Measure.restrict_le_self
  have hh (x : UnitTorus) (hx : x ∈ ({p.1,p.2}:Set UnitTorus)) :
      ∀ᵐ z ∂(ν₀).restrict Q, ‖chilled a b x z‖ ≤ (D+L)*A/b.S^2 ∧
        ‖f x z - chilled a b x z‖ ≤ (D+L)*A/b.S^2*Real.exp (-(γ*A^2)) := by
    filter_upwards [ae_restrict_mem hQ] with z hz
    have ha := (stage).pos
    have hh := hpatch (hrest z hz x hx)
    constructor
    · exact ((hf x z).bound (board.fit.pos hk) hu hκ.le).trans (div_le_div_of_nonneg_right
        ((le_add_of_nonneg_left hD).trans (le_mul_of_one_le_right (add_nonneg hD hL)
          (by linarith only [(stage).large]))) (sq_nonneg _))
    exact hh.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) ha.le) (sq_nonneg _))
      (Real.exp_pos _).le)
  have hp₁ := hh p.1 (by simp)
  have hp₂ := hh p.2 (by simp)
  have hc := hv.live_dist hi hj hr hβ hg hm (F:=f p.1) (G:=f p.2)
    (F':=chilled a b p.1) (G':=chilled a b p.2) hp₁ hp₂
  have hsk : a.S = (rad k)^2 := by
    change Real.exp (- -Real.log (rad k))^2 = _
    rw [neg_neg,Real.exp_log (board.fit.pos hk)]
  have sk := (stage).scheduled board.fit board.small hk
  have ht' := relay_change board hd hs hi hj hv hil sk.bound sk.arc p hp hm
    ((ae_restrict_mem hQ).mono fun z hz => by
      refine ⟨hsafe hz,?_⟩
      change Rest (stageRoom) _ _ _ (A^2*Real.exp (Real.log (rad k))) z
      rw [Real.exp_log (board.fit.pos hk)]
      exact hrest z hz p.2 (by simp))
  rw [← hsk]
  refine (hc.sub ht' (by decide)).major ?_
  exact .of_forall fun z => by
    rw [report_normal, relay_regroup board hi hk hj X p z,←mul_sub,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg a.positive.le 3)]
    have he : a.S ≤ 1 := hsk.trans_le (pow_le_one₀ (board.fit.pos hk).le hu)
    refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ a.positive.le he)).trans_eq ?_
    exact congrArg norm (sub_right_comm _ _ _)

theorem relay_mix (hd : DecisionJets W (ρ₀) m B) (hs : board.DecisionSignals)
    (hi : i ≤ endIndex) (hk : k ≤ endIndex) (hj : j ≤ endIndex)
    (hv : Full board X 128 H c)
    (hr : ReadySwitch (stage)) (hβ : 1/β ≤ Real.exp A)
    (hil : indices i ≤ indices k) (p : Ends)
    {Q : Set Z₀} (hQ : MeasurableSet Q)
    (hsafe : Q ⊆ (stageRoom).safe (indices k))
    (hrest : ∀ z ∈ Q, ∀ x ∈ ({p.1,p.2}:Set UnitTorus),
       Rest (stageRoom) (indices i) (indices k) x (A^2*rad k) z)
    (h₁ : MeasurePreserving Prod.fst μ ν₀)
    (h₂ : MeasurePreserving Prod.snd μ ν₀)
    (he : ∀ᵐ z ∂μ.restrict (Q ×ˢ Q), ∀ x ∈ ({p.1,p.2}:Set UnitTorus),
      ∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) x) →
        (stage).potentialAt (indices k) w z.1 (v:H₀) = (stage).potentialAt (indices k) w z.2 (v:H₀))
    (hR : 0 ≤ R) (a : PulseLensCharges q)
    (hp : Alarm.Thermal.Slender (rtime k)) (hb : 4*(board.site hi).S ≤ (board.site hk).S)
    {Y : ℝ} (hrow : HeatRows ((ν₀).restrict Q) (current board hi hj X) (board.site hi).positive Y)
    (hc : ∀ u : Ends, dist u.1 p.1 + dist u.2 p.2 < R/1000 →
      Capped (μ.restrict (Q ×ˢ Q)) 128 (reportDelta board hi hj X u)
        (quietRate a.κ R (rad k)*Y)) :
    Capped (μ.restrict (Q ×ˢ Q)) 128 (reportDelta board hk hj X p)
      (2*relayPrice a A c H (board.site hi).S (rad k) Y R) := by
  let b := board.site hi
  let a' := board.site hk
  let f := chilled a' b
  let g := traceEntry board hi hj X (f p.1) (f p.2)
  have ht := board.fit.pos hk
  have ht₀ : a'.S = (rad k)^2 := by
    change Real.exp (- -Real.log (rad k))^2 = _
    rw [neg_neg,Real.exp_log ht]
  have hu : rad k ≤ 1 := (Real.exp_log ht).symm.trans_le hp.1
  have hb' : b.S ≤ a'.S := by unfold b a'; linarith only [hb,(board.site hi).positive]
  have τi := (stage).scheduled board.fit board.small hi
  have τk := (stage).scheduled board.fit board.small hk
  have hl := a.legs (stageRoom) τi.bound τk.bound τi.arc τk.arc hp hb
  simp only [Real.exp_log ht] at hl
  obtain ⟨hl₁,hl₂⟩ := hl
  have ht' := relay_approx board hd hs hi hk hj hv hr hβ hil p hQ hsafe hrest hu a.hD a.hγ
    a.hL a.hκ (a.shell (stageRoom) τk.bound τk.arc hp) hl₁ (fun {_ _} hz => by
      exact a.patch (stageRoom) hil τk.bound τi.arc τk.arc hp (by rw [Real.exp_log ht]; exact hz) hb')
  have tr (x : UnitTorus) (hx : x ∈ ({p.1,p.2}:Set UnitTorus)) :
      ∀ᵐ z ∂μ.restrict (Q ×ˢ Q), LocalLeg
        (warm_pos b.positive) (f x z.1 - f x z.2) x (rad k) a.κ
          (a.L/b.S^2 * quietRate a.κ R (rad k)) := by
    filter_upwards [he] with z hz
    exact hl₂ (x:=x) (y:=x) hR (by rw [dist_self]; positivity) (hz x hx)
  have hL := relay_trace board hi hj h₁ h₂ hQ hrow hc a.hκ ht hu a.hL
    (F:=f p.1) (G:=f p.2) (hl₁ p.1) (hl₁ p.2) (tr _ (by simp)) (tr _ (by simp))
  have hh : Capped (μ.restrict (Q ×ˢ Q)) 128
      (fun z => ((a'.S^3:ℝ):ℂ)*g z.1 - ((a'.S^3:ℝ):ℂ)*g z.2)
      (2*((rad k)^2)^3 * legCost a.hκ a.L (rad k) b.S Y R) := by
    rw [mul_assoc, mul_left_comm, ←ht₀]
    refine hL.weighted (pow_nonneg a'.positive.le 3) (.of_forall fun z => ?_)
    dsimp only [g]
    rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg a'.positive.le 3)]
  rw [mul_assoc] at hh
  refine relay_add (F:=fun z => Reading.report a'.positive (current board hk hj X z) p)
    (G:=fun z => ((a'.S^3:ℝ):ℂ)*g z) h₁ h₂ hQ ht' hh


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end