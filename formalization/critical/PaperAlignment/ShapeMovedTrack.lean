import PaperAlignment.ShapeMovedGuard
import PaperAlignment.ShapeMovedQuiet
import Critical.SpatialRestartRelayTrack
import Critical.SpatialRestartRelayMature
import PaperAlignment.ShapeMovedBudget

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedTrackOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedTrackSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedTrackBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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
local notation "size" => 15*(M*Real.log N)*rad j
local notation "rr" => (M*Real.log N*rad j)
structure RelayTrack (i j : ℕ) (X : Bloc) (μ : Measure (Z₀ × Z₀))
    (x : UnitTorus) (H c : ℝ) : Prop where
  jet : DecisionJets W (ρ₀) m B
  signal : board.DecisionSignals
  regime : ∃ C : ℝ, Regime C N τ
  plate : ∃ J : ℝ, w ∈ Plate β J A
  scale : Full board X 128 H c
  switches : ReadySwitch (stage)
  exp_beta : 1/β ≤ Real.exp A
  width : 2+2*(ρ₀).radius+2*m.d.φ.radius ≤ M*Real.log N
  upper : 15*(M*Real.log N) ≤ A^3
  box : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2
  mollifier : 2*(ρ₀).radius ≤ A
  cutoff : m.d.φ.radius ≤ A
  dependency : m.dependency ≤ A
  paired : SharedPrefix W (level (stage) N τ j) (testing (15*(M*Real.log N)*rad j) x) μ
  before : indices i < indices j
  room : A^8*Real.sqrt ((stage).grid.t (indices i + 1)) ≤ 15*(M*Real.log N)*rad j


variable {board} {x : UnitTorus}

theorem RelayTrack.beginning (u : RelayTrack board i j X μ x H c)
    (hi : i ≤ endIndex) (hj : j < endIndex)
    (hH : 0 < H) {κ Y t : ℝ} (h : LiveTest board hi hj.le X H c t Y κ (rr))
    (p : Ends) (hx : dist p.2 x ≤ 2*(rr)) :
    let Q := board.shelter i j x
    Capped (μ.restrict (Q ×ˢ Q)) 128 (reportDelta board hi hj.le X p)
      (quietRate κ (rr) t * Y) := by
  intro Q
  obtain ⟨_,hg⟩ := u.regime
  obtain ⟨_,hw⟩ := u.plate
  obtain ⟨L,E,hb,hfee⟩ := h.price
  have hD := h.diameter
  have hv : 0 ≤ A^3*rad i := by have := (stage).pos; have := board.fit.pos hi; positivity
  have ht := relay_start board u.jet u.signal hg hi hj u.scale hH hw
    u.width u.box u.mollifier u.cutoff u.dependency x u.paired u.before u.room
    (by linarith only [hD,hv]) p
    (by linarith only [hD,hv,hx]) hb
  have hs : Q ⊆ (stageRoom).safe (indices i) :=
    fun _ hz => Shot.later_safe (stageRoom) u.before.le hz.1
  exact (ht.mono hfee).mono_measure (Measure.restrict_mono (Set.prod_mono hs hs) le_rfl)

theorem RelayTrack.step (u : RelayTrack board i j X μ x H c)
    (h₁ : i ≤ l) (h₂ : l ≤ k) (h₃ : k ≤ j) (hj : j < endIndex)
    (p : Ends) (hx : NearPair x p (2*(rr))) (a : PulseLensCharges q)
    (hp : Alarm.Thermal.Slender (rtime k))
    (hk : k ≤ endIndex) (hl : l ≤ endIndex)
    (hb : 4*(board.site hl).S ≤ (board.site hk).S)
    {Y : ℝ} (hrow : HeatRows ((ν₀).restrict (board.shelter i j x))
      (current board hl hj.le X) (board.site hl).positive Y)
    (hc : ∀ v : Ends, dist v.1 p.1 + dist v.2 p.2 < (rr)/1000 →
      Capped (μ.restrict (board.shelter i j x ×ˢ board.shelter i j x)) 128 (reportDelta board hl hj.le X v)
        (quietRate a.κ (rr) (rad k)*Y)) :
    let Q := board.shelter i j x
    Capped (μ.restrict (Q ×ˢ Q)) 128 (reportDelta board hk hj.le X p)
      (2*relayPrice a A c H (board.site hl).S (rad k) Y (rr)) := by
  intro Q
  obtain ⟨_,hg⟩ := u.regime
  obtain ⟨_,hw⟩ := u.plate
  have h₁' := board.level_le hl h₁ hg
  have h₂' := board.level_le hk h₂ hg
  have h₃' := board.level_le hj.le h₃ hg
  have hv := board.fit.pos hj.le
  have hsize := mul_le_mul_of_nonneg_right u.upper hv.le
  have hn' : 0 ≤ rr := by
    have hu : 0 ≤ M*Real.log N := by linarith only [u.width,(ρ₀).radius_nonneg,m.d.φ.radius_nonneg]
    exact mul_nonneg hu hv.le
  have he := board.relay_potential u.jet u.signal hg hj hw u.width u.box u.mollifier u.cutoff
    u.dependency x u.paired u.before u.room (by linarith only [hsize,hn'])
    (h₁'.trans h₂') h₃'
  have hy : ∀ y ∈ ({p.1,p.2}:Set UnitTorus), dist y x ≤ 2*(rr) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro y (rfl|rfl)
    · exact hx.1
    exact hx.2
  refine relay_mix board u.jet u.signal hl hk hj.le u.scale u.switches u.exp_beta h₂'
    p (board.shelter_meas _ hj.le _) (fun _ hz => Shot.later_safe (stageRoom) h₃' hz.1)
    ?_ u.paired.left u.paired.right ?_ hn' a hp hb hrow hc
  · intro z hz y hy'
    refine board.shelter_rest hz h₁' h₃' ?_
    have h₄ : 2*(A^2*rad k) ≤ A^3*rad j := by
      rw [←mul_assoc,pow_succ' A 2]
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (by linarith only [(stage).large] : 2 ≤ A) (sq_nonneg _))
        (board.fit.site_le hg h₃ hj.le) (board.fit.pos hk).le (by have := (stage).pos;positivity)
    linarith only [h₄,hy _ hy',hsize,hn']
  rw [show (size)/15 = (rr) by ring] at he
  exact he.mono fun _ hz y hy' => hz y (hy y hy')


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedMatureOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedMatureSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedMatureBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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
def PriorHeat (hk : k < endIndex) (X : Bloc) (H : ℝ) : Prop :=
  ∀ p : PT, Capped (board.pointLaw (k+1)) 128
    (fun z => Reading.report (board.site hk.le).positive (current board hk.le hk X z) p) (N*H)

theorem relay_rows (h : Regime C N τ) (hk : k < endIndex) (X : Bloc) (hn : 1 ≤ N) (hH : 0 ≤ H)
    (hg : PriorHeat board hk X H)
    (Q : Set Z₀) (hQ : Q ⊆ (stageRoom).safe (indices (k+1))) :
    HeatRows ((ν₀).restrict Q) (current board (i:=k) (k:=k+1) hk.le hk X)
      (board.site hk.le).positive (N*H) := by
  have hn' := zero_lt_one.trans_le hn
  have hs : Q ⊆ (stageRoom).safe (indices k) := by
    intro z hz
    exact Shot.later_safe (stageRoom) (board.level_le hk (Nat.le_succ k) h) (hQ hz)
  refine ⟨(live_mem board hk.le hk X).1.mono_measure (Measure.restrict_mono hs le_rfl),
    mul_nonneg hn'.le hH,?_⟩
  intro p
  exact (hg p).mono_measure (Measure.restrict_mono hQ le_rfl)

theorem relay_pairing (a : PulseLensCharges q) (hM : relayWidth a ≤ M)
    (hM' : 0 < M) (hτ : 0 < τ) (c : ℝ)
    (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] :
    ∀ᶠ N in atTop,
    ∀ {P : ProbabilityMeasure Ω} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ ψ : UnitTorusMollifier} {B : ℝ} {m : Method q.setup}
      {A : ℝ} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {w : Input} (board : Board (F.pinned r₀) w N τ M)
      {k : ℕ} (hj : k+1 < Tangent.Radii.count N A τ),
      pdepth τ 32 < k+1 →
    ∀ {X : Bloc} {H : ℝ} {x : UnitTorus} {μ : Measure ((ℕ→Ω)×(ℕ→Ω))} [IsProbabilityMeasure μ],
      0 < H →
      ∀ i, k+1-(pdepth τ 32+1) ≤ i → i ≤ k →
      A^16*Tangent.Radii.radius N A τ i ≤ Tangent.Radii.radius N A τ k →
      RelayTrack board i (k+1) X μ x H c → RangeBudget board (k:=k+1) X hj H (a.κ/12000) le_rfl →
      PriorHeat board hj.le X H →
      let R := M*Real.log N*Tangent.Radii.radius N A τ (k+1)
      let Q := board.shelter i (k+1) x
      ∀ p : Ends, NearPair x p (3/2*R) →
        Capped (μ.restrict (Q ×ˢ Q)) 128 (reportDelta board hj.le hj.le X p) (N^(-80:ℝ)*H) := by
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (relay_guard q Ω a c 1)
  obtain ⟨A₁,h₁'⟩ := eventually_atTop.1 (relay_reduce a c)
  have hκ : 0 < a.κ/12000 := by have := a.hκ; positivity
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop A₁,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (200*Real.pi), relay_room a hM',relay_wide a hM,
    Shot.Thermal.gain_power hτ hκ (biasSteps τ*5) (4*(feeRate a.hκ*a.L^2))]
    with N hn₀ hn₁ hn hπ hv hw hg P W φ ψ B m A F r₀ w board k hj hj' X H x μ _ hH i ilo hik hij u ht hu R Q p hp
  obtain ⟨C,h⟩ := u.regime
  have hk : k < Tangent.Radii.count N A τ := hj.le
  have hi := hik.trans hk.le
  have hn' := board.fit.low
  have hA := hn.trans hn'
  have ha := (F.pinned r₀).pos
  have hr := board.fit.pos hk.le
  have hr' := board.fit.pos hj.le
  obtain ⟨hsep,hquot,hupper,hgain,hr₁,hr₂,hr₃⟩ := hv hn hn' h hr hr'
    (board.fit.ratio hk).1 (h.bounds board.fit hk).2.2
  have hsize : 2 ≤ M*Real.log N := by
    linarith only [u.width,(TwoLoop.Return.FinitePart.segment φ ψ r₀.val r₀.property).radius_nonneg,m.d.φ.radius_nonneg]
  have hR : Tangent.Radii.radius N A τ (k+1) ≤ R :=
    le_mul_of_one_le_left hr'.le (by linarith only [hsize])
  have hR' := hr'.trans_le hR
  let Y := Real.exp (a.κ/12000*N^(τ/2))*H
  have hY : H ≤ Y := le_mul_of_one_le_left hH.le
    (Real.one_le_exp_iff.mpr (by have := a.hκ;have := board.fit.positive;positivity))
  have hm' := hH.le.trans hY
  have hrow : HeatRows ((Seed.product P : Measure (ℕ → Ω)).restrict
      (board.room.self_of_nhds.safe (level (F.pinned r₀) N τ i))) (current board hi hj.le X)
      (board.site hi).positive Y :=
    ⟨(live_mem board hi hj.le X).1,hm',ht i ilo (hik.trans (Nat.le_succ k))⟩
  have hl := h₀' A (hn₀.trans hn') board u.switches u.dependency hi hj.le u.scale hH hY hrow
    hij (show Tangent.Radii.radius N A τ k ≤ R by linarith only [hR,hsep,hr])
    (by simpa only [one_mul] using hr₁)
  have hsub : Q ⊆ board.room.self_of_nhds.safe (level (F.pinned r₀) N τ (k+1)) := fun _ hz => hz.1
  have hsub' := Measure.restrict_mono
    (show Q ⊆ board.room.self_of_nhds.safe (level (F.pinned r₀) N τ i) from
      fun _ hz => Shot.later_safe _ u.before.le (hsub hz))
    (le_refl (Seed.product P : Measure (ℕ → Ω)))
  have hrow₀ : HeatRows ((Seed.product P : Measure (ℕ → Ω)).restrict Q)
      (current board hi hj.le X) (board.site hi).positive Y :=
    ⟨hrow.measured.mono_measure hsub',hm',fun y => (hrow.prices y).mono_measure hsub'⟩
  have hrow₁ := relay_rows board h hk X hn hH.le hu Q hsub
  have hs₀ := (board.relay_face_price u.switches (hπ.trans hn') hi).1
  obtain ⟨hs₁,hl₁,hu₁⟩ := board.relay_face_price u.switches (hπ.trans hn') hk.le
  obtain ⟨_,hl₂,hu₂⟩ := board.relay_face_price u.switches (hπ.trans hn') hj.le
  have hratio : (Tangent.Radii.radius N A τ k)^2/(board.site hi).S ≤ A^(biasSteps τ) := by
    rw [div_le_iff₀ (board.site hi).positive,board.site_time]
    refine (board.fit.site_ratio h hik hk.le).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hA ?_) (sq_nonneg _))
    unfold biasSteps
    omega
  have hfee := hg ha board.fit.high hgain
  rw [pow_mul] at hfee
  have hfee' := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by have := (board.site hi).positive; positivity) hratio 5)
    (show (0:ℝ) ≤ 4*(feeRate a.hκ*a.L^2) by
      have := feeRate_nn a.hκ
      positivity)).trans hfee
  have hb₁ : 4*(board.site hi).S ≤ (board.site hk.le).S := by
    rw [board.site_time,board.site_time]
    have hx : 2*Tangent.Radii.radius N A τ i ≤ Tangent.Radii.radius N A τ k :=
      (mul_le_mul_of_nonneg_right ((by linarith only [(F.pinned r₀).large] : 2 ≤ A).trans
        (le_self_pow₀ hA (by decide : (16:ℕ) ≠ 0))) (board.fit.pos hi).le).trans hij
    linarith only [pow_le_pow_left₀ (mul_nonneg zero_le_two (board.fit.pos hi).le) hx 2]
  have hm := h₁' A (hn₁.trans hn') hH.le (board.site hi).positive hr
    (by rw [← board.site_time hk.le];linarith only [hb₁,(board.site hi).positive])
    hu₁ hs₀ hm' hr₂ hfee'
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hgain hκ.le)) hH.le)
  have hd : 4*(board.site hk.le).S ≤ (board.site hj.le).S := by
    rw [board.site_time,board.site_time]
    linarith only [pow_le_pow_left₀ (mul_nonneg zero_le_two hr.le) hsep 2]
  obtain ⟨hw₁,hw₂,hw₃⟩ := hw hH.le (board.site hk.le).positive hr'
    (by rwa [board.site_time]) board.fit.high (le_refl (N*H))
  have he := h₁' A (hn₁.trans hn') hH.le (board.site hk.le).positive hr'
    (by rw [← board.site_time hj.le];linarith only [hd,(board.site hk.le).positive])
    hu₂ hs₁ (mul_nonneg (zero_le_one.trans hn) hH.le) hr₃ hw₁ hw₂
  have hReq : R = M*Real.log N*Tangent.Radii.radius N A τ (k+1) := rfl
  refine Capped.mono (u.step hik (Nat.le_succ k) le_rfl hj p ?_ a hl₂ hj.le hk.le hd hrow₁ ?_)
    (he.trans (mul_le_mul_of_nonneg_right hw₃ hH.le))
  · exact ⟨hp.1.trans (by linarith only [hR',hReq]),hp.2.trans (by linarith only [hR',hReq])⟩
  intro v hv'
  have hp' := hp.extend hv'
  have hh : NearPair x v (2*R) :=
    ⟨hp'.1.trans (by linarith only [hR',hReq]),hp'.2.trans (by linarith only [hR',hReq])⟩
  refine Capped.mono (u.step le_rfl hik (Nat.le_succ k) hj v hh a hl₁ hk.le hi hb₁ hrow₀ ?_)
    (hm.trans ?_)
  · intro y hy
    exact u.beginning hi hj hH hl y ((hp'.extend hy).2.trans (by linarith only [hR',hReq]))
  have hlo : 2*(R/Tangent.Radii.radius N A τ (k+1)) ≤ R/Tangent.Radii.radius N A τ k := by
    rw [←mul_div_assoc,div_le_div_iff₀ hr' hr]
    linarith only [mul_le_mul_of_nonneg_left hsep hR'.le]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (le_mul_of_one_le_left hH.le hn)
    hH.le (Real.exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_left hlo a.hκ.le]


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end