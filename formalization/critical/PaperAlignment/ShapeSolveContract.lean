import PaperAlignment.ShapeSolveGates
import PaperAlignment.ShapeMovedFull
import Critical.TangentThermalGateAggregate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveContractOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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
local instance solveContractSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solveContractBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Shot.Thermal Shot.Backheat
open scoped Classical
open Shot
local notation "Z₀" => (ℕ → Ω)
local notation "Dᵣ" => UnitTorusDomain
local notation "sizeᵢ" => A^3*(rad i)

variable {o n r : ℕ} {L : ℝ}
open Alarm.OffBall.Collar Outer.Residual
variable {E : Set (ℕ → Ω)} {x : UnitTorus} {t S : ℝ} {p : Ends}
def pastRate (hi : i ≤ endIndex) (X : Bloc) (k : ℕ) (z : Z₀) :=
  (stageRoom).maskRate k z (v₀ X) (totalMotion board hi X k z)

theorem past_sum (hi : i ≤ endIndex) (X : Bloc) (h : Regime C N τ)
    (hl : l ≤ F.grid.k) (hil : indices i ≤ l) :
    ∀ᵐ z ∂ν₀, z ∈ (stageRoom).safe l →
      totalMotion board hi X l z - totalMotion board hi X (indices i) z =
        ∑ k ∈ Finset.Ico (indices i) l, (stage).update k (pastRate board hi X k z) := by
  let d := shapeMotion board hi X
  have ha : 1 ≤ A := board.fit.positive.le.trans board.fit.low
  have hu : Shot.Propagates (stageRoom) 0 d.response (indices i) l := by
    refine (stageRoom).propagates _ _ _ _ board.room hl ?_
    intro r hr
    apply d.silent ha
    intro k _
    exact Nat.lt_succ.mpr ((board.level_le hi k.1.1.1.isLt.le h).trans (Finset.mem_Ico.mp hr).1)
  have he := (stageRoom).shape_follows hl hu (v₀ X)
    ((stageRoom).shapeJet φ ψ (v₀ X) X.1) (scanScale X)
  filter_upwards [(ae_restrict_iff' ((stageRoom).safe_meas hl)).mp he] with z hz hs
  exact (stageRoom).charges z (v₀ X) (totalMotion board hi X · z) (hz hs) hil le_rfl

variable {board}
theorem GateVector.apply {hi : i ≤ endIndex} (h : GateVector board X hi E k x R L)
    (hk : k < (stage).grid.k) (hr : 0 ≤ R) {ρ : ℝ} (hr' : ρ+(Real.sqrt ((stage).grid.t (k+1))) ≤ R*(Real.sqrt ((stage).grid.t (k+1)))) :
    ∃ Y : Z₀ → ℝ, (∀ z, 0 ≤ Y z) ∧ Bound ((ν₀).restrict E) 16 Y (sensorBudget m R * L) ∧
      ∀ z, ∀ f : UnitTorusDomain, Screen.Supported f (testing ρ x) →
        ‖(stage).update k (pastRate board hi X k z) (f:H₀)‖ ≤ Shot.priceAt (stage) k * Y z * ‖(f:H₀)‖ := by
  obtain ⟨hL,U,hU,hu,hb,hp,hG⟩ := h
  have he (a) : eLpNorm (fun z => U z a) ((16:ℕ):ℝ≥0∞) ((ν₀).restrict E) ≤ ENNReal.ofReal L := by
    simpa using hp a
  obtain ⟨Y,hY,hy,hy',hq⟩ := (stageRoom).mask_local_moment hk
    (arcDirectionAt (rad 0) w.2.1.2.1 X) (totalMotion board hi X k) (show 0 < (16:ℕ) by decide) hL hr
    U hU hu hb he x hG
  exact ⟨Y,hY,⟨mul_nonneg (sensorBudget_nonneg _ _) hL,hy,hy'⟩,fun z f hf =>
    applied_update k _ (hY z) f hf fun a ha => hq z a (ha.trans hr')⟩


variable (board)
theorem past_rates (X : Bloc) (hi : i ≤ endIndex) {E : Set (ℕ → Ω)}
    {x : UnitTorus} (h : GateRates board X hi E l x o L)
    (ha : 1 ≤ A) (hs : 0 < S) (ht : (stage).grid.t l ≤ S)
    (hl : l ≤ (stage).grid.k) (hu : S ≤ A^o*(board.site hi).S) (hL : 0 ≤ L) :
    ∃ Y : Z₀ → ℝ, (∀ z, 0 ≤ Y z) ∧
      Bound ((ν₀).restrict E) 16 Y ((q.setup.loss.K*A)*(sensorBudget m (gateWidth A o)*L)) ∧
      ∀ z, ∀ f : UnitTorusDomain, Screen.Supported f (testing (Room.saved (s:=(stage)) l) x) →
        ‖(∑ k ∈ Finset.Ico (indices i) l, (stage).update k (pastRate board hi X k z)) (f:H₀)‖ ≤
          q.setup.M*A^o/S*Y z*‖(f:H₀)‖ := by
  let T := Finset.Ico (indices i) l
  have hQ (k) (hk : k ∈ T) := gate_range (s:=(stage)) (k:=k) ha hs ht
    (hu.trans (mul_le_mul_of_nonneg_left
      (board.site_earlier hi (Finset.mem_Ico.mp hk).1 ((Finset.mem_Ico.mp hk).2.trans_le hl))
      (pow_nonneg (by positivity) o)))
  have he (k) (hk : k ∈ T) := (h k hk).apply ((Finset.mem_Ico.mp hk).2.trans_le hl)
    (by unfold gateWidth; positivity) (hQ k hk).1
  choose! Y hY hb hy using he
  refine ⟨fun z => ∑ k ∈ T, Y k z,fun z => Finset.sum_nonneg fun k hk => hY k hk z,?_,?_⟩
  · have hh : T.card ≤ (stage).grid.k := by unfold T; rw [Nat.card_Ico]; omega
    exact (Bound.uniform_sum (T:=Y) (by decide : (16:ℕ) ≠ 0) T hb).mono
      (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hh).trans (stage).grid.count)
        (mul_nonneg (sensorBudget_nonneg _ _) hL))
  intro z f hf
  dsimp only
  rw [ContinuousLinearMap.sum_apply,Finset.mul_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => (hy k hk z f hf).trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hQ k hk).2
    (hY k hk z)) (norm_nonneg _)


variable {board}
theorem GateRates.contracted {hi : i ≤ endIndex}
    (h : GateRates board X hi E l p.2 o L) (hx : Regime C N τ)
    (hs : Move.Full board X 128 H c)
    (ha : 1 ≤ A) (hl : l ≤ (stage).grid.k) (ht : t ∈ (stage).grid.arc l)
    (hil : indices i ≤ l) (hu : radiusTime t ≤ A^o*(board.site hi).S) (hL : 0 ≤ L)
    (hE : E ⊆ (stageRoom).safe l) (hp : (stageRoom).Port hl ht γ)
    (he : Real.exp A^7*Real.exp (-(γ*A^2)) ≤ 1) :
    Capped ((ν₀).restrict E) 16
      (Shot.changeJet ((stageRoom).contact hl ht) (totalMotion board hi X (indices i)) (totalMotion board hi X l) p)
      (gatePrice q A (radiusTime t) o * (q.setup.loss.K*A*(sensorBudget m (gateWidth A o)*L)) +
      gateError A γ * (4*(Real.exp (c*A)*H))) := by
  have hS := ((stage).grid.onArc hl ht).before
  change (stage).grid.t l ≤ RealAxis.HeatSymbol.time (-t) at hS
  rw [RealAxis.HeatSymbol.time,neg_neg] at hS
  obtain ⟨Y,hY,hY',h'⟩ := past_rates board X hi h ha (Alarm.Mass.pos t) hS hl hu hL
  have h₁ := hs.supplied128 hi hl
  have h₂ := hs.supplied128 hi ((stage).scheduled board.fit board.small hi).bound
  obtain ⟨U,hU,hU'⟩ := (h₁.sub h₂ (by decide))
  have hB := hY'.scale (gatePrice q A (radiusTime t) o)
  have hC := ((hU.limit (by decide : 16 ≤ 128)).mono_measure
    (Measure.restrict_le_self (s:=E))).scale (gateError A γ)
  rw [Real.norm_of_nonneg (gatePrice_nonneg _ (stage).pos.le (Alarm.Mass.pos t).le _)] at hB
  rw [Real.norm_of_nonneg (gateError_nonneg _ _),←add_mul,show (2:ℝ)+2=4 by norm_num] at hC
  refine ⟨_,hB.add hC (by decide),?_⟩
  have hh : ∀ᵐ z ∂(ν₀).restrict E, z ∈ (stageRoom).safe l :=
    ae_mono (Measure.restrict_mono hE le_rfl) (ae_restrict_mem ((stageRoom).safe_meas hl))
  filter_upwards [hh,ae_restrict_of_ae hU',ae_restrict_of_ae (past_sum board hi X hx hl hil)] with z hz hz' hz''
  refine (board.gate_tail hl ht hp he _ _ z p (o:=o) (hY z) ?_).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz' (gateError_nonneg _ _)))
  intro u hu
  rw [hz'' hz]
  exact h' z u hu


end ShapeGauges
end Critical.Shield.Method.Vary
end
