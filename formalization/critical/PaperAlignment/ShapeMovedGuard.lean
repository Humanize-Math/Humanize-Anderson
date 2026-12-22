import PaperAlignment.ShapeSolveRemote
import PaperAlignment.ShapeMovedQuiet
import PaperAlignment.ShapeMovedRead
import Critical.SpatialRestartRelayGuard
import Critical.SpatialRestartRelaySmall
import Critical.SpatialRestartRelayEarly

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedGuardOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedGuardSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedGuardBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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
local notation "sizeᵢ" => A^3*(rad i)

theorem relay_small (hd : DecisionJets W (ρ₀) m B) (hs : board.DecisionSignals)
    (h : Regime C N τ) (hi : i ≤ endIndex) (hj : j < endIndex)
    (X : Bloc) (hw : w ∈ Plate β J A)
    (hM : 2+2*(ρ₀).radius+2*m.d.φ.radius ≤ M*Real.log N)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*(ρ₀).radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    (x : UnitTorus) (hp : SharedPrefix W (indices j) (testing (size) x) μ)
    (hl : indices i < indices j)
    (hr : A^8*Real.sqrt ((stage).grid.t (indices i + 1)) ≤ size)
    (hD : 32770*(sizeᵢ) ≤ (size)/20)
    (p : Ends) (hx : dist p.2 x ≤ (size)*3/20)
    {E L : ℝ} (hh : SlotSize (board.site hi) (sizeᵢ) L E) (hH : 0 < H) :
    ∀ᵐ z ∂μ,
      z.1 ∈ (stageRoom).safe (indices i) → z.2 ∈ (stageRoom).safe (indices i) →
      ‖Reading.report (board.site hi).positive (current board hi hj.le X z.1) p -
        Reading.report (board.site hi).positive (current board hi hj.le X z.2) p‖ ≤
        4096*L^11*Real.sqrt E*((H+‖kinetic (forward (rₓ) w.2.1.2.1 X).2.1‖) +
          (‖force board hi hj.le X z.1‖+‖force board hi hj.le X z.2‖)) := by
  obtain ⟨_,_,h₁⟩ := board.scheduled_radius h hi
  have hA := board.fit.positive.le.trans board.fit.low
  have hpi := board.fit.pos hi
  have h₂ : Real.sqrt ((stage).grid.t (indices i+1)) ≤ 2*(sizeᵢ) :=
    h₁.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hpi.le
      (one_le_pow₀ hA)) (by norm_num))
  have h₃ : 0 ≤ (sizeᵢ) := by positivity
  have hv := totalMotion_reach board hj.le X (board.level_open hi)
  obtain ⟨h₄,_,h₅⟩ := board.long_interior hw (board.level_open hi) hB hφ hm ha hr
  have he := read_twin board hd h hj X hw (board.level_open hi) hl hM x hp h₄ h₅
  filter_upwards [he,hp.right.quasiMeasurePreserving.ae hv] with z hz hT hz₁ hz₂
  rw [current_eq board,current_eq board]
  have move (y : UnitTorus) (hy : dist y x ≤ 32769*(sizeᵢ) + (size)*3/20)
      (u : Dᵣ) (hu' : Inside (u:H₀) y (sizeᵢ)) : Inside (u:H₀) x ((size)/5) := by
    filter_upwards [hu'] with v hv'
    intro he
    apply hv'
    intro hq
    apply he
    exact (dist_triangle v y x).trans
      ((add_le_add (show dist v y ≤ (sizeᵢ) from hq) hy).trans (by linarith only [hD,h₃]))
  have hq : dist p.2 x ≤ 32769*(sizeᵢ) + (size)*3/20 := by linarith only [h₃,hx]
  refine hh.report_east _ _ _ hH ?_ ?_ ?_
  · intro hxy u h'
    apply (show (stage).potentialAt (indices i) w z.1 (u:H₀) = (stage).potentialAt (indices i) w z.2 (u:H₀) →
        (board.site hi).b.V z.1 (u:H₀) = (board.site hi).b.V z.2 (u:H₀) by
      rw [(stageRoom).potential,(stageRoom).potential]; exact fun h => h)
    apply hz.1
    rcases h' with h'|h'
    · exact move p.1 ((dist_triangle _ p.2 _).trans (add_le_add hxy hx)) u h'
    exact move p.2 hq u h'
  · intro u v _ hv'
    obtain ⟨hv,he'⟩ := hz.2 hz₁ hz₂ (v:H₀) (move p.2 hq v hv')
    unfold Board.level at hv he'
    have hm : totalMotion board hj.le X (indices i) z.1 (v:H₀) =
        totalMotion board hj.le X (indices i) z.2 (v:H₀) := by
      rw [totalMotion_eq,totalMotion_eq]
      simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply]
      exact congrArg₂ (·-·) hv (congrArg (fun y : H₀ =>
        (((-normalization A (rad 0) w.2.1.2.1 X:ℝ)):ℂ) • y) he')
    exact congrArg (fun y : H₀ => ⟪(u:H₀),y⟫_ℂ) hm
  · intro hxy u v hu' hv'
    rw [←inner_conj_symm]
    have he : (sizeᵢ) + Real.sqrt ((stage).grid.t (indices i+1)) + (sizeᵢ) < dist p.2 p.1 := by
      rw [dist_comm]
      linarith only [hxy,h₂,Real.sqrt_nonneg ((stage).grid.t (indices i+1))]
    erw [hT hz₂ hv' hu' he,map_zero]

theorem relay_start (hd : DecisionJets W (ρ₀) m B) (hs : board.DecisionSignals)
    (h : Regime C N τ) (hi : i ≤ endIndex) (hj : j < endIndex)
    (hV : Full board X 128 H c) (hH : 0 < H) (hw : w ∈ Plate β J A)
    (hM : 2+2*(ρ₀).radius+2*m.d.φ.radius ≤ M*Real.log N)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*(ρ₀).radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    (x : UnitTorus) (hp : SharedPrefix W (indices j) (testing (size) x) μ)
    (hl : indices i < indices j)
    (hr : A^8*Real.sqrt ((stage).grid.t (indices i + 1)) ≤ size)
    (hD : 32770*(sizeᵢ) ≤ (size)/20)
    (p : Ends) (hx : dist p.2 x ≤ (size)*3/20)
    {E L : ℝ} (hh : SlotSize (board.site hi) (A^3*rad i) L E) :
    let G := (stageRoom).safe (indices i)
    Capped (μ.restrict (G ×ˢ G)) 128
      (fun z => Reading.report (board.site hi).positive (current board hi hj.le X z.1) p -
        Reading.report (board.site hi).positive (current board hi hj.le X z.2) p)
      (4096*L^11*Real.sqrt E*((H+‖kinetic (forward (rₓ) w.2.1.2.1 X).2.1‖) +
        4*(Real.exp (c*A)*H))) := by
  intro G
  let V := H+‖kinetic (forward (rₓ) w.2.1.2.1 X).2.1‖
  let C := 4096*L^11*Real.sqrt E
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num)
    (pow_nonneg (zero_le_one.trans hh.large) _)) (Real.sqrt_nonneg _)
  obtain ⟨Y,hY,hy⟩ := live_force board hV hi hj.le
  let ν := μ
  have h₁ : MeasurePreserving Prod.fst ν ν₀ := hp.left
  have h₂ : MeasurePreserving Prod.snd ν ν₀ := hp.right
  have hh' : Bound ν 128 (fun _ => V) V :=
    Bound.constant (le_of_eq (Real.norm_of_nonneg (show 0 ≤ V by unfold V;positivity)))
  have ht' := (hh'.add ((hY.lift _ h₁).add (hY.lift _ h₂) (by decide)) (by decide)).scale C
  rw [Real.norm_of_nonneg hC,show 2*(Real.exp (c*A)*H)+2*(Real.exp (c*A)*H) =
    4*(Real.exp (c*A)*H) by ring] at ht'
  refine ⟨_,ht'.mono_measure Measure.restrict_le_self,?_⟩
  have hG : MeasurableSet G := (stageRoom).safe_meas ((stage).scheduled board.fit board.small hi).bound
  apply (ae_restrict_iff' (hG.prod hG)).mpr
  filter_upwards [relay_small board hd hs h hi hj X hw hM hB hφ hm ha x hp hl hr hD p hx hh hH,
    h₁.quasiMeasurePreserving.ae hy,h₂.quasiMeasurePreserving.ae hy] with z hz hy₁ hy₂ hv
  exact (hz hv.1 hv.2).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (add_le_add hy₁ hy₂)) hC)

theorem relay_guard (q : Plan β) (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] (a : PulseLensCharges q) (c D : ℝ) :
    ∀ᶠ A in atTop,
    ∀ {P : ProbabilityMeasure Ω} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ ψ : UnitTorusMollifier} {B : ℝ} {m : Method q.setup}
      {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {w : Input} {N τ M : ℝ}
      (board : Board (F.pinned r₀) w N τ M),
      ReadySwitch (F.pinned r₀) → m.dependency ≤ A →
      ∀ {i k : ℕ} (hi : i ≤ Tangent.Radii.count N A τ)
        (hk : k ≤ Tangent.Radii.count N A τ) {X : Bloc} {H Y r R : ℝ},
      Full board X 128 H c → 0 < H → H ≤ Y →
      HeatRows ((Seed.product P : Measure (ℕ → Ω)).restrict (board.room.self_of_nhds.safe (level (F.pinned r₀) N τ i)))
        (current board hi hk X) (board.site hi).positive Y →
      A^16*Tangent.Radii.radius N A τ i ≤ r → r ≤ R → R ≤ D*A*r →
      LiveTest board hi hk X H c r Y a.κ R := by
  obtain ⟨γ,hγ,hs⟩ := scheduled_slot q Ω
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3:ℝ) (1/100)
    (by norm_num)).const_mul 2304
  rw [mul_zero] at he
  filter_upwards [hs,guard_fee hγ a.hκ c D,eventually_ge_atTop (20000000:ℝ),
    he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with A hs hc hA ht P W φ ψ B m F r₀ w N τ M board hR hd i k hi hk X H Y r R
      hv hH hY hy hr hr' hu
  let f := Tangent.Radii.radius N A τ
  have hp : 0 < f i := board.fit.pos hi
  have ha := (F.pinned r₀).pos
  have hy' : 1 ≤ A := by linarith only [hA]
  have hb : 20000000*(A^3*f i) ≤ R := by
    refine le_trans ?_ (hr.trans hr')
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hA
      (pow_nonneg ha.le 3)).trans (by rw [←pow_succ']; exact pow_le_pow_right₀ hy' (by decide : 4 ≤ 16))) hp.le
  have he' : 20*m.dependency*A*f i ≤ R := by
    refine le_trans ?_ hb
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hp.le
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
      (by norm_num : (0:ℝ) ≤ 20)) ha.le).trans ?_
    rw [mul_assoc,←sq]
    exact mul_le_mul (by norm_num : (20:ℝ) ≤ 20000000)
      (pow_le_pow_right₀ hy' (by decide : 2 ≤ 3)) (sq_nonneg _) (by norm_num)
  refine ⟨hy,?_,hb,he'⟩
  have hl : 9*(256*(A^3*Real.exp (Real.log (f i)))) ≤ 1 := by
    rw [Real.exp_log hp]
    have hu' := (Real.log_le_iff_le_exp hp).mp (board.radius_upper hi)
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,
      show -(1/100)*A = -A/100 by ring] at ht
    linarith only [ht,mul_le_mul_of_nonneg_left hu' (pow_nonneg ha.le 3)]
  have hj := (F.pinned r₀).scheduled board.fit board.small hi
  have hs' := hs board.room.self_of_nhds hj.bound hj.arc hR hl
  change SlotSize (board.site hi) (A^3*Real.exp (Real.log (f i))) _ _ at hs'
  rw [Real.exp_log hp] at hs'
  refine ⟨_,_,hs',hc ((by positivity : 0 < A^16*f i).trans_le hr)
    hu hH hY ?_⟩
  let v := forward (f 0) w.2.1.2.1 X
  exact (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans
    ((norm_fst_le v.2).trans ((norm_snd_le v).trans hv.1)))


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedEarlyOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedEarlySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedEarlyBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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
theorem read_finish (hd : DecisionJets W (ρ₀) m B) (hd' : board.DecisionSignals)
    (h : Regime C N τ) (hb : 0 < B) (hj : j < endIndex)
    (X : Bloc) (hw : w ∈ Plate β J A)
    (hM : 2+2*(ρ₀).radius+2*m.d.φ.radius ≤ M*Real.log N) (hr : 15*(M*Real.log N) ≤ A^3)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*(ρ₀).radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    (x : UnitTorus) (hp : SharedPrefix W (indices j) (testing (size) x) μ) :
    ∀ᵐ z ∂μ,
      z.1 ∈ (stageRoom).safe (indices j) → z.2 ∈ (stageRoom).safe (indices j) →
      Rest (stageRoom) (nearFace (stage) N τ j) (indices j) x (A^3*rad j) z.1 →
      Rest (stageRoom) (nearFace (stage) N τ j) (indices j) x (A^3*rad j) z.2 →
      ∀ u : UnitTorusDomain, Screen.Supported u (testing ((size)/5) x) →
        (stage).potentialAt (indices j) w z.1 (u:H₀) = (stage).potentialAt (indices j) w z.2 (u:H₀) ∧
        totalMotion board hj.le X (indices j) z.1 (u:H₀) =
          totalMotion board hj.le X (indices j) z.2 (u:H₀) := by
  have hl := board.level_open hj.le
  have hh : 1 ≤ 15*(M*Real.log N) := by
    linarith only [hM, (ρ₀).radius_nonneg, m.d.φ.radius_nonneg]
  have hv := board.fit.pos hj.le
  have hpos : 0 < size := mul_pos (zero_lt_one.trans_le hh) hv
  obtain ⟨i,hi,hu,ht⟩ := board.saved_cut h hb hj.le hh hr
  have hf := board.nearFace_first hj le_rfl hl hi.le ht
  have hsmall : (size)/5 ≤ A^3*rad j := (div_le_self hpos.le (by norm_num)).trans
    (mul_le_mul_of_nonneg_right hr hv.le)
  have he := hi.trans hl
  have hc : 0 < (size)/5 + m.cost (stage).grid (⌊A⌋₊:ℝ) i ∧
      2*((size)/5 + m.cost (stage).grid (⌊A⌋₊:ℝ) i) + 2*m.padding (ρ₀) (stageRoom).data.i (stage).grid i ≤ size := by
    rcases hu with rfl|hu
    · simp only [Method.cost,Finset.range_zero,Finset.sum_empty,add_zero]
      have hp₁ := board.tiny_padding hw hl hi.le (S:=(rad j)^2)
        (by rw [Real.sqrt_sq hv.le]; exact board.fit.site_le h (Nat.zero_le _) hj.le)
        ((Real.sqrt_le_iff.mp (board.saved_between hj.le).1).2)
      rw [Real.sqrt_sq hv.le] at hp₁
      refine ⟨by positivity,?_⟩
      linarith only [hp₁,mul_le_mul_of_nonneg_right hM hv.le,
        mul_le_mul_of_nonneg_right hh hv.le,hv]
    obtain ⟨h₁,_,h₂⟩ := board.long_interior hw he hB hφ hm ha hu
    exact ⟨h₁,h₂⟩
  let v := forward (rₓ) w.2.1.2.1 X
  have htw := read_twin board hd h hj X hw he hi hM x hp hc.1 hc.2
  have hq := near_quiet board hd hd' hi.le hl.le hj.le X x ((size)/5)
  have hsafe : (stageRoom).safe (indices j) ⊆ (stageRoom).safe i := Shot.later_safe (stageRoom) hi.le
  filter_upwards [htw,hp.left.quasiMeasurePreserving.ae hq,
    hp.right.quasiMeasurePreserving.ae hq] with z hz h₁ h₂
  intro hv₁ hv₂ hr₁ hr₂ u hu
  obtain ⟨he₁,he₂⟩ := h₁ hv₁ (hr₁.inside hf hsmall) u hu
  obtain ⟨he₃,he₄⟩ := h₂ hv₂ (hr₂.inside hf hsmall) u hu
  obtain ⟨hp',hq'⟩ := hz.2 (hsafe hv₁) (hsafe hv₂) (u:H₀) hu
  refine ⟨he₁.trans ((hz.1 (u:H₀) hu).trans he₃.symm),he₂.trans (Eq.trans ?_ he₄.symm)⟩
  change (inputJet (stageRoom) (rₓ) X i z.1 + normalization A (rₓ) w.2.1.2.1 X •
      (shapeMotion board hj.le X).response i z.1 : Op) (u:H₀) =
      (inputJet (stageRoom) (rₓ) X i z.2 + normalization A (rₓ) w.2.1.2.1 X •
        (shapeMotion board hj.le X).response i z.2 : Op) (u:H₀)
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, hp', hq']

theorem relay_normal (hj : j ≤ endIndex) (X : Bloc) (z : Z₀) (p : Ends) :
    let a := board.site hj
    let T := totalMotion board hj X (indices j) z
    let v := (forward (rₓ) w.2.1.2.1 X).2.1
    Reading.report a.positive (current board hj hj X z) p =
      ((a.S^3:ℝ):ℂ)* -slotOutput a z v T (normalPulse a p.1) (normalPulse a p.2) := by
  intro a T v
  unfold T
  rw [report_normal,current_eq board,Shot.entry]
  rfl

theorem relay_initial_bound (hj : j ≤ endIndex) (X : Bloc)
    {r P E D : ℝ} (hP : 0 ≤ P)
    (hv : ‖kinetic (forward (rₓ) w.2.1.2.1 X).2.1‖ ≤ (board.site hj).S*D)
    (hT : Capped ((ν₀).restrict ((stageRoom).safe (indices j))) 256 (totalMotion board hj X (indices j)) D)
    (hleg : ∀ z x, EarlyLeg (board.site hj) z (normalPulse (board.site hj) x) x r P E)
    (p : Ends) :
    Capped ((ν₀).restrict ((stageRoom).safe (indices j))) 256
      (fun z => Reading.report (board.site hj).positive (current board hj hj X z) p)
      (4*P^2*(board.site hj).S*(2*D)) := by
  obtain ⟨Y,hY,hy⟩ := hT
  have hn := hY.pos
  have hc : Bound ((ν₀).restrict ((stageRoom).safe (indices j))) 256 (fun _ => D) D :=
    (Bound.constant (μ:=ν₀) (Real.norm_of_nonneg hn).le).mono_measure Measure.restrict_le_self
  have hs := (board.site hj).positive
  rw [two_mul]
  refine (hc.add hY (by decide)).capped.weighted (by positivity) ?_
  filter_upwards [hy] with z hz
  rw [relay_normal board hj X z p,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),norm_neg]
  refine (relay_graph (board.site hj) z _ (totalMotion board hj X (indices j) z) hP hv
    (hleg z _) (hleg z _)).trans ?_
  exact mul_le_mul_of_nonneg_left ((add_le_add le_rfl hz).trans (le_abs_self _)) (by positivity)

theorem relay_initial_difference (hj : j ≤ endIndex) (X : Bloc)
    {r P E D : ℝ} (hP : 1 ≤ P) (hE : 0 ≤ E) (he : E ≤ 1)
    (hv : ‖kinetic (forward (rₓ) w.2.1.2.1 X).2.1‖ ≤ (board.site hj).S*D)
    {Q : Set Z₀} (hq : MeasurableSet Q)
    (hT : Capped ((ν₀).restrict Q) 128 (totalMotion board hj X (indices j)) D)
    (hleg : ∀ z x, EarlyLeg (board.site hj) z (normalPulse (board.site hj) x) x r P E)
    (h₁ : MeasurePreserving Prod.fst μ ν₀) (h₂ : MeasurePreserving Prod.snd μ ν₀)
    (p : Ends)
    (hpair : ∀ᵐ z ∂μ, z.1 ∈ Q → z.2 ∈ Q →
      let a := board.site hj
      let F := fun w y => a.G w (normalPulse a y)
      ‖F z.1 p.1 - F z.2 p.1‖ ≤ E/a.S ∧
      ‖F z.1 p.2 - F z.2 p.2‖ ≤ E/a.S ∧
      ∀ u : UnitTorusDomain, Alarm.Inside (u:H₀) p.2 r →
        totalMotion board hj X (indices j) z.1 (u:H₀) = totalMotion board hj X (indices j) z.2 (u:H₀)) :
    let S := (board.site hj).S
    Capped (μ.restrict (Q ×ˢ Q)) 128 (reportDelta board hj hj X p)
      (2*((S^3*earlyCost P E S)*(2*D))) := by
  exact relay_twin_rows (board.site hj) (totalMotion board hj X (indices j))
    (fun z => Reading.report (board.site hj).positive (current board hj hj X z) p)
    (forward (rₓ) w.2.1.2.1 X).2.1 hP hE he hv hq hT hleg h₁ h₂ p
    (fun z => relay_normal board hj X z p) hpair

def relayWindow (X : Bloc) (hj : j ≤ endIndex) (H L : ℝ) : Prop :=
  let a := board.site hj
  (∀ z, ‖a.b.V z‖ ≤ L/a.S) ∧
  H+‖kinetic (forward (rₓ) w.2.1.2.1 X).2.1‖ ≤ L*H ∧
  Capped ((ν₀).restrict ((stageRoom).safe (indices j))) 256 (totalMotion board hj X (indices j)) (L*H/a.S)

variable {board}
theorem relay_low (a : PulseInitial q) {o : ℕ}
    (ho : 1 ≤ o) (hb : 0 < B) (hH : 0 < H)
    (hj : j < endIndex)
    (hh : relayWindow board X hj.le H (A^o)) (hc : a.C ≤ A)
    (hs : Alarm.Thermal.Slender (rtime j))
    (hd : DecisionJets W (ρ₀) m B) (hd' : board.DecisionSignals)
    (h : Regime C N τ) (hw : w ∈ Plate β J A)
    (hM : 2+2*(ρ₀).radius+2*m.d.φ.radius ≤ M*Real.log N) (hr : 15*(M*Real.log N) ≤ A^3)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*(ρ₀).radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    (x : UnitTorus) (hp : SharedPrefix W (indices j) (testing (size) x) μ)
    (p : Ends) (hx : NearPair x p (3/2*(M*Real.log N*rad j)))
    (hR : a.C ≤ M*Real.log N)
    (hbad : 2*(ν₀).real ((stageRoom).safe (indices j) \ board.relayCalm j x) ≤ Real.exp (-A/80)) :
    let S := (board.site hj.le).S
    let P₀ := 12*(A^o)^2
    let D := A^o * H/S
    let E := Real.exp (-(a.γ*(M*Real.log N)))
    Capped (μ.restrict ((stageRoom).safe (indices j) ×ˢ (stageRoom).safe (indices j))) 128
      (reportDelta board hj.le hj.le X p)
      (2*((S^3*earlyCost P₀ E S)*(2*D))+2*(4*P₀^2*S*(2*D)*Real.exp (-(A/(80*256))))) := by
  intro S P₀ D E
  let S₁ := (stageRoom).safe (indices j)
  let Q := board.relayCalm j x
  let R := M*Real.log N*rad j
  have hr' := board.fit.pos hj.le
  have h₁ : 2 ≤ M*Real.log N := by linarith only [hM,(ρ₀).radius_nonneg,m.d.φ.radius_nonneg]
  have h₂ : 0 < R := mul_pos (zero_lt_two.trans_le h₁) hr'
  have hS : 0 < S := (board.site hj.le).positive
  have hv : ‖kinetic (forward (rₓ) w.2.1.2.1 X).2.1‖ ≤ (board.site hj.le).S*D := by
    refine le_trans ((le_add_of_nonneg_left hH.le).trans hh.2.1) ?_
    change A^o * H ≤ S*(A^o * H/S)
    rw [mul_div_cancel₀ _ hS.ne']
  have hP : 1 ≤ A^o := one_le_pow₀ (by linarith only [(stage).large])
  have hP' : 1 ≤ P₀ := by unfold P₀; linarith only [one_le_pow₀ (n:=2) hP]
  have hm' : M*Real.log N = R/Real.exp (rtime j) := by
    rw [Real.exp_log hr']
    exact (mul_div_cancel_right₀ _ hr'.ne').symm
  let v := (stage).scheduled board.fit board.small hj.le
  obtain ⟨hl,hu⟩ := a.leg (stageRoom) v.bound v.arc hs h₂ hP
    (hc.trans (le_self_pow₀ (by linarith only [(stage).large]) (Nat.ne_of_gt ho)))
    (hR.trans_eq hm') hh.1
  have he : initialError a.γ R (rtime j) = E := by unfold initialError;rw [←hm']
  have he₀ : 0 ≤ E := (Real.exp_pos _).le
  have he₁ : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg a.pos.le (zero_le_two.trans h₁)))
  have hleg (z : Z₀) (y : UnitTorus) :
      EarlyLeg (board.site hj.le) z (normalPulse (board.site hj.le) y) y (initialRadius R) P₀ E := by
    rw [←he]
    exact hl z y
  have ht := relay_initial_bound board hj.le X (zero_le_one.trans hP') hv hh.2.2 hleg p
  have hq := board.relayCalm_meas hj.le x
  have hj' := (stageRoom).safe_meas v.bound
  let F := fun z => Reading.report (board.site hj.le).positive (current board hj.le hj.le X z) p
  refine relay_failure (F:=F) hp.left hp.right hj' hq hbad ?_
    (fun ν hν hsmall => relay_curtail ht hν hsmall)
  have hc' : Capped ((ν₀).restrict S₁) 128 (totalMotion board hj.le X (indices j)) D := by
    have hc₀ := hh.2.2.short Set.univ (K:=0) (by
      rw [mul_zero,Real.exp_zero,Measure.real_def,Measure.restrict_apply_univ]
      exact measureReal_le_one)
    rw [Measure.restrict_univ,neg_zero,Real.exp_zero,mul_one] at hc₀
    exact hc₀
  have hT := hc'.mono_measure (Measure.restrict_mono (show Q ⊆ S₁ from fun _ hz => hz.1) le_rfl)
  refine relay_initial_difference board hj.le X hP' he₀ he₁ hv hq hT hleg hp.left hp.right p ?_
  filter_upwards [read_finish board hd hd' h hb hj X hw hM hr hB hφ hm ha x hp] with z hz hz₁ hz₂
  have hz' := hz hz₁.1 hz₂.1 hz₁.2 hz₂.2
  have sub (y : UnitTorus) (hy : dist y x ≤ 3/2*R) {r : ℝ} (hd : r ≤ R/5)
      (u : UnitTorusDomain) (h₀' : Screen.Supported u (testing r y)) :
      Screen.Supported u (testing ((size)/5) x) := by
    have hsize : (size) = 15*R := by unfold R;ring
    filter_upwards [h₀'] with v hv' hv''
    refine hv' (fun h => hv'' ?_)
    change dist v y ≤ r at h
    change dist v x ≤ (size)/5
    exact (dist_triangle _ y _).trans (by linarith only [hsize,h₂,h,hy,hd])
  have hcmp (y : UnitTorus) (hy : dist y x ≤ 3/2*R) :
      let b := board.site hj.le
      ‖b.G z.1 (normalPulse b y)-b.G z.2 (normalPulse b y)‖ ≤ E/b.S := by
    rw [←he]
    exact hu (x:=y) (y:=y) (by rw [dist_self];positivity)
      (fun u hv' => (hz' u (sub y hy le_rfl u hv')).1)
  exact ⟨hcmp _ hx.1,hcmp _ hx.2,fun u hu' =>
    (hz' u (sub p.2 hx.2 (by unfold initialRadius;linarith only [h₂]) u hu')).2⟩


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end