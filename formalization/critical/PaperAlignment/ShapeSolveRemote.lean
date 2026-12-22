import PaperAlignment.ShapeMovedQuiet
import PaperAlignment.ShapeSolveClear
import Critical.TangentSlotNearWork
import Critical.TangentSlotNearLive

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveLiveOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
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
local instance solveLiveSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solveLiveBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Shot.Thermal Shot.Backheat
open scoped Classical
open Shot
local notation "Z₀" => (ℕ → Ω)
local notation "Dᵣ" => UnitTorusDomain
local notation "sizeᵢ" => A^3*(rad i)
theorem live_kit (h : Regime C N τ)
    (hτ : 0 < τ) (hi : i ≤ endIndex) (hk : k ≤ endIndex) (X : Bloc)
    (hw : w ∈ Plate β J A) {S Uleg : ℝ} (ht : rad k ≤ Real.sqrt S)
    (hs : (stage).grid.t (indices i) ≤ S)
    (hF : nearThreshold m (blend) M ≤ Uleg) (hr : Cubic.Warm.zone N Uleg τ S ≤ R)
    (hL : (20*m.dependency)*A*rad i ≤ R) (x : UnitTorus) :
    ∀ᵐ z ∂twins W (testing R x),
      (∀ u : H₀, Inside u x (R/5) → (stage).potentialAt (indices i) w z.1 u =
        (stage).potentialAt (indices i) w z.2 u) ∧
      (z.1 ∈ (stageRoom).safe (indices i) → z.2 ∈ (stageRoom).safe (indices i) →
        ∀ u : H₀, Inside u x (R/5) → Move.force board hi hk X z.1 u = Move.force board hi hk X z.2 u) := by
  have hl := (board.scheduled_radius h hi).1
  obtain ⟨_,hr',hp⟩ := board.near_base hw hτ hl
    ((board.fit.site_le h (Nat.zero_le k) hk).trans ht) hs hF hr
  have hc : (stage).grid.t (indices i) ≤ (rad i)^2 := by
    have hu := ((stage).grid.onArc hl.le ((stage).scheduled board.fit board.small hi).arc).before
    change (stage).grid.t (indices i) ≤ RealAxis.HeatSymbol.time (-Real.log (rad i)) at hu
    rwa [RealAxis.HeatSymbol.time,neg_neg,Real.exp_log (board.fit.pos hi)] at hu
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (by linarith only [(stage).large] : 1 ≤ A)
  let c := m.cost (stage).grid (⌊A⌋₊:ℝ) (indices i)
  have hc₀ : 0 ≤ c := Finset.sum_nonneg fun a _ =>
    (Real.sqrt_nonneg _).trans (m.reach_large hn (Real.sqrt_pos.mpr ((stage).grid.pos (a+1))))
  have hb : c ≤ m.dependency*A*rad i := by
    have := m.dependency_pos
    have := (stage).pos
    have := board.fit.pos hi
    unfold c
    change indices i < (stage).grid.k at hl
    generalize indices i = l at hl hc ⊢
    change m.cost (stage).grid (⌊A⌋₊:ℝ) l ≤ _
    change (stage).grid.t l ≤ _ at hc
    change l < (stage).grid.k at hl
    clear hp
    cases l with
    | zero =>
      simp only [Method.cost,Finset.range_zero,Finset.sum_empty]
      positivity
    | succ l =>
      refine (m.cost_bound (stage).grid (zero_lt_one.trans_le hn) l (Nat.lt_of_succ_lt hl)).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.floor_le (stage).pos.le) m.dependency_pos.le)
        ((Real.sqrt_le_sqrt hc).trans_eq (Real.sqrt_sq (board.fit.pos hi).le))
        (Real.sqrt_nonneg _) (mul_pos m.dependency_pos (stage).pos).le
  exact short_twin board h hτ hk X hw hl ht hF hr x
    (by change 0 < R/5+c;positivity)
    (by change 2*(R/5+c)+_ ≤ R; linarith only [hp _ le_rfl,hb,hL])

theorem live_separate (h : Regime C N τ)
    (hi : i ≤ endIndex) (hk : k ≤ endIndex) (X : Bloc) (p : Ends)
    {E L : ℝ} (hh : SlotSize (board.site hi) (sizeᵢ) L E) (hH : 0 < H)
    (hx : 32769*(sizeᵢ) < dist p.1 p.2) :
    ∀ᵐ z ∂ν₀, z ∈ (stageRoom).safe (indices i) →
      ‖Reading.report (board.site hi).positive (Move.current board hi hk X z) p‖ ≤
        4096*L^11*Real.sqrt E*(H+‖kinetic (forward (rad 0) w.2.1.2.1 X).2.1‖ + ‖Move.force board hi hk X z‖) := by
  obtain ⟨_,_,h₁⟩ := board.scheduled_radius h hi
  have ha := board.fit.positive.le.trans board.fit.low
  have hp := board.fit.pos hi
  have h₂ : Real.sqrt ((stage).grid.t (indices i+1)) ≤ 2*(sizeᵢ) :=
    h₁.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hp.le
      (one_le_pow₀ ha)) (by norm_num))
  filter_upwards [totalMotion_reach board hk X (board.scheduled_radius h hi).1] with z hz hv
  rw [Move.current_eq]
  refine hh.report_west _ _ hH hx ?_
  intro u v hu hv'
  rw [←inner_conj_symm]
  have he : (sizeᵢ) + Real.sqrt ((stage).grid.t (indices i+1)) + (sizeᵢ) < dist p.2 p.1 := by
    rw [dist_comm]
    linarith only [hx,h₂,Real.sqrt_nonneg ((stage).grid.t (indices i+1))]
  erw [hz hv hv' hu he,map_zero]

theorem live_replicate
    (h : Regime C N τ) (hτ : 0 < τ) (hi : i ≤ endIndex) (hk : k ≤ endIndex)
    (X : Bloc) (hw : w ∈ Plate β J A) {S Uleg : ℝ} (ht : rad k ≤ Real.sqrt S)
    (hu : (stage).grid.t (indices i) ≤ S)
    (hF : nearThreshold m (blend) M ≤ Uleg) (hr : Cubic.Warm.zone N Uleg τ S ≤ R)
    (hL : (20*m.dependency)*A*rad i ≤ R)
    (hM : 32770*(sizeᵢ) ≤ R/10)
    (x : UnitTorus) (p : Ends) (hx : dist p.2 x ≤ R/10)
    {E L : ℝ} (hh : SlotSize (board.site hi) (sizeᵢ) L E) (hH : 0 < H) :
    ∀ᵐ z ∂twins W (testing R x),
      z.1 ∈ (stageRoom).safe (indices i) → z.2 ∈ (stageRoom).safe (indices i) →
      ‖Reading.report (board.site hi).positive (Move.current board hi hk X z.1) p -
        Reading.report (board.site hi).positive (Move.current board hi hk X z.2) p‖ ≤
        4096*L^11*Real.sqrt E*((H+‖kinetic (forward (rad 0) w.2.1.2.1 X).2.1‖) +
          (‖Move.force board hi hk X z.1‖+‖Move.force board hi hk X z.2‖)) := by
  obtain ⟨_,_,h₁⟩ := board.scheduled_radius h hi
  have ha := board.fit.positive.le.trans board.fit.low
  have hp := board.fit.pos hi
  have h₂ : Real.sqrt ((stage).grid.t (indices i+1)) ≤ 2*(sizeᵢ) :=
    h₁.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hp.le
      (one_le_pow₀ ha)) (by norm_num))
  have h₃ : 0 ≤ (sizeᵢ) := by positivity
  have hv := totalMotion_reach board hk X (board.scheduled_radius h hi).1
  filter_upwards [live_kit board h hτ hi hk X hw ht hu hF hr hL x,
    (Twin.second ν₀ (OffBall.rawInfo W (testing R x)).le).quasiMeasurePreserving.ae hv]
    with z hz hT hz₁ hz₂
  rw [Move.current_eq,Move.current_eq]
  have move (y : UnitTorus) (hy : dist y x ≤ 32769*(sizeᵢ) + R/10)
      (u : Dᵣ) (hu' : Inside (u:H₀) y (sizeᵢ)) : Inside (u:H₀) x (R/5) := by
    filter_upwards [hu'] with v hv'
    intro he
    apply hv'
    intro hq
    apply he
    exact (dist_triangle v y x).trans
      ((add_le_add (show dist v y ≤ (sizeᵢ) from hq) hy).trans (by linarith only [hM]))
  have hq : dist p.2 x ≤ 32769*(sizeᵢ) + R/10 := by linarith only [h₃,hx]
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
    erw [hz.2 hz₁ hz₂ (v:H₀) (move p.2 hq v hv')]
    rfl
  · intro hxy u v hu' hv'
    rw [←inner_conj_symm]
    have he : (sizeᵢ) + Real.sqrt ((stage).grid.t (indices i+1)) + (sizeᵢ) < dist p.2 p.1 := by
      rw [dist_comm]
      linarith only [hxy,h₂,Real.sqrt_nonneg ((stage).grid.t (indices i+1))]
    erw [hT hz₂ hv' hu' he,map_zero]

theorem live_single (h : Regime C N τ)
    (hi : i ≤ endIndex) (hk : k ≤ endIndex)
    (hV : Move.Full board X 128 H c) (hH : 0 < H)
    {E L : ℝ} (hh : SlotSize (board.site hi) (A^3*rad i) L E) (p : Ends)
    (hx : 32769*(A^3*rad i) < dist p.1 p.2) :
    Capped ((ν₀).restrict ((stageRoom).safe (indices i))) 128
      (fun z => Reading.report (board.site hi).positive (Move.current board hi hk X z) p)
      (4096*L^11*Real.sqrt E*(H+‖kinetic (forward (rad 0) w.2.1.2.1 X).2.1‖ +
        2*(Real.exp (c*A)*H))) := by
  let V := H+‖kinetic (forward (rad 0) w.2.1.2.1 X).2.1‖
  let C := 4096*L^11*Real.sqrt E
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num)
    (pow_nonneg (zero_le_one.trans hh.large) _)) (Real.sqrt_nonneg _)
  obtain ⟨Y,hY,hy⟩ := Move.live_force board hV hi hk
  have hh' : Bound ν₀ 128 (fun _ => V) V :=
    Bound.constant (le_of_eq (Real.norm_of_nonneg (show 0 ≤ V by unfold V;positivity)))
  have ht := (hh'.add hY (by decide)).scale C
  rw [Real.norm_of_nonneg hC] at ht
  refine ⟨_,ht.mono_measure Measure.restrict_le_self,?_⟩
  apply (ae_restrict_iff' ((stageRoom).safe_meas ((stage).scheduled board.fit board.small hi).bound)).mpr
  filter_upwards [live_separate board h hi hk X p hh hH hx, hy] with z hz hv hs'
  exact (hz hs').trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hv) hC)

theorem live_double
    (h : Regime C N τ) (hτ : 0 < τ) (hi : i ≤ endIndex) (hk : k ≤ endIndex)
    (hV : Move.Full board X 128 H c) (hH : 0 < H)
    (hw : w ∈ Plate β J A) {S Uleg : ℝ} (ht : rad k ≤ Real.sqrt S)
    (hu : (stage).grid.t (indices i) ≤ S)
    (hF : nearThreshold m (blend) M ≤ Uleg) (hr : Cubic.Warm.zone N Uleg τ S ≤ R)
    (hL : (20*m.dependency)*A*rad i ≤ R)
    (hM : 32770*(A^3*rad i) ≤ R/10)
    (x : UnitTorus) (p : Ends) (hx : dist p.2 x ≤ R/10)
    {E L : ℝ} (hh : SlotSize (board.site hi) (A^3*rad i) L E) :
    let G := (stageRoom).safe (indices i)
    Capped ((twins W (testing R x)).restrict (G ×ˢ G)) 128
      (fun z => Reading.report (board.site hi).positive (Move.current board hi hk X z.1) p -
        Reading.report (board.site hi).positive (Move.current board hi hk X z.2) p)
      (4096*L^11*Real.sqrt E*((H+‖kinetic (forward (rad 0) w.2.1.2.1 X).2.1‖) +
        4*(Real.exp (c*A)*H))) := by
  intro G
  let V := H+‖kinetic (forward (rad 0) w.2.1.2.1 X).2.1‖
  let C := 4096*L^11*Real.sqrt E
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num)
    (pow_nonneg (zero_le_one.trans hh.large) _)) (Real.sqrt_nonneg _)
  obtain ⟨Y,hY,hy⟩ := Move.live_force board hV hi hk
  let ν := twins W (testing R x)
  have h₁ : MeasurePreserving Prod.fst ν ν₀ := Twin.first ν₀ (OffBall.rawInfo W (testing R x)).le
  have h₂ : MeasurePreserving Prod.snd ν ν₀ := Twin.second ν₀ (OffBall.rawInfo W (testing R x)).le
  have hh' : Bound ν 128 (fun _ => V) V :=
    Bound.constant (le_of_eq (Real.norm_of_nonneg (show 0 ≤ V by unfold V;positivity)))
  have ht' := (hh'.add ((hY.lift _ h₁).add (hY.lift _ h₂) (by decide)) (by decide)).scale C
  rw [Real.norm_of_nonneg hC,show 2*(Real.exp (c*A)*H)+2*(Real.exp (c*A)*H) =
    4*(Real.exp (c*A)*H) by ring] at ht'
  refine ⟨_,ht'.mono_measure Measure.restrict_le_self,?_⟩
  have hG : MeasurableSet G := (stageRoom).safe_meas ((stage).scheduled board.fit board.small hi).bound
  apply (ae_restrict_iff' (hG.prod hG)).mpr
  filter_upwards [live_replicate board h hτ hi hk X hw ht hu hF hr hL hM x p hx hh hH,
    h₁.quasiMeasurePreserving.ae hy,h₂.quasiMeasurePreserving.ae hy] with z hz hy₁ hy₂ hv
  exact (hz hv.1 hv.2).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (add_le_add hy₁ hy₂)) hC)


end ShapeGauges
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveRemoteOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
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
local instance solveRemoteSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solveRemoteBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Shot.Thermal Shot.Backheat
open scoped Classical
open Shot
local notation "Z₀" => (ℕ → Ω)
local notation "Dᵣ" => UnitTorusDomain
local notation "sizeᵢ" => A^3*(rad i)
theorem live_remote (h : Regime C N τ)
    (hi : i ≤ endIndex) (hk : k ≤ endIndex)
    (hV : Move.Full board X 128 H c) (hH : 0 < H)
    {E L : ℝ} (hh : SlotSize (board.site hi) (A^3*rad i) L E)
    {r κ Y T : ℝ}
    (hrow : HeatRows ((ν₀).restrict ((stageRoom).safe (indices i))) (Move.current board hi hk X) (board.site hi).positive Y)
    (hR : 20000000*(A^3*rad i) ≤ R)
    (hfee : 4096*L^11*Real.sqrt E*(H+‖kinetic (forward (rad 0) w.2.1.2.1 X).2.1‖ +
      2*(Real.exp (c*A)*H)) ≤ quietRate κ R r*Y)
    {x y : UnitTorus} (hxy : R/240 ≤ dist x y)
    (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (hT : 0 ≤ T)
    {Uleg G : Z₀ → H₀}
    (hF : ∀ᵐ z ∂((ν₀).restrict ((stageRoom).safe (indices i))), LocalLeg (warm_pos (board.site hi).positive) (Uleg z) x r κ T)
    (hG : ∀ᵐ z ∂((ν₀).restrict ((stageRoom).safe (indices i))), LocalLeg (warm_pos (board.site hi).positive) (G z) y r κ T) :
    Capped ((ν₀).restrict ((stageRoom).safe (indices i))) 128 (fun z => (((board.site hi).S^3:ℝ):ℂ)*⟪Uleg z,Move.current board hi hk X z (G z)⟫_ℂ)
      ((T*T)*(radialCost (half_pos hκ)*r^4*(quietRate κ R r*Y))) := by
  refine hrow.suppressed ?_ hκ hr hu hT hT hF hG
  intro u hz
  refine (live_single board h hi hk hV hH hh u ?_).mono hfee
  have hp := dist_triangle x u.1 y
  rw [dist_comm x u.1] at hp
  have ha := (stage).pos
  have hv := board.fit.pos hi
  linarith only [hR,hz,hxy,hp,dist_triangle u.1 u.2 y,
    show 0 ≤ A^3*rad i by positivity]

theorem live_nearby
    (h : Regime C N τ) (hτ : 0 < τ) (hi : i ≤ endIndex) (hk : k ≤ endIndex)
    (hV : Move.Full board X 128 H c) (hH : 0 < H)
    (hw : w ∈ Plate β J A) {S Uleg₀ : ℝ} (ht : rad k ≤ Real.sqrt S)
    (hu' : (stage).grid.t (indices i) ≤ S)
    (hF₀ : nearThreshold m (blend) M ≤ Uleg₀) (hr' : Cubic.Warm.zone N Uleg₀ τ S ≤ R)
    (hL : (20*m.dependency)*A*rad i ≤ R)
    {E L : ℝ} (hh : SlotSize (board.site hi) (A^3*rad i) L E)
    {r κ Y T : ℝ}
    (hrow : HeatRows ((ν₀).restrict ((stageRoom).safe (indices i))) (Move.current board hi hk X) (board.site hi).positive Y)
    (hR : 20000000*(A^3*rad i) ≤ R)
    (hfee : 4096*L^11*Real.sqrt E*((H+‖kinetic (forward (rad 0) w.2.1.2.1 X).2.1‖) +
      4*(Real.exp (c*A)*H)) ≤ quietRate κ R r*Y)
    {x y : UnitTorus} (hxy : dist x y ≤ R/240)
    (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (hT : 0 ≤ T)
    {Uleg G : Z₀ → H₀} {Q : Set Z₀} (hQ : Q ⊆ (stageRoom).safe (indices i))
    (hF : ∀ z, LocalLeg (warm_pos (board.site hi).positive) (Uleg z) x r κ T)
    (hG : ∀ z, LocalLeg (warm_pos (board.site hi).positive) (G z) y r κ T)
    (hF' : ∀ᵐ z ∂(twins W (testing R x)).restrict (Q ×ˢ Q), LocalLeg
      (warm_pos (board.site hi).positive) (Uleg z.1 - Uleg z.2) x r κ (T * quietRate κ R r))
    (hG' : ∀ᵐ z ∂(twins W (testing R x)).restrict (Q ×ˢ Q), LocalLeg
      (warm_pos (board.site hi).positive) (G z.1 - G z.2) y r κ (T * quietRate κ R r)) :
    Capped ((twins W (testing R x)).restrict (Q ×ˢ Q)) 128
      (fun z => (((board.site hi).S^3:ℝ):ℂ)*⟪Uleg z.1,Move.current board hi hk X z.1 (G z.1)⟫_ℂ -
        (((board.site hi).S^3:ℝ):ℂ)*⟪Uleg z.2,Move.current board hi hk X z.2 (G z.2)⟫_ℂ)
      (2*feeRate hκ*r^4*T^2*Y*quietRate κ R r) := by
  have h₁ := Twin.first ν₀ (OffBall.rawInfo W (testing R x)).le
  have h₂ := Twin.second ν₀ (OffBall.rawInfo W (testing R x)).le
  have hb : MeasurableSet ((stageRoom).safe (indices i)) :=
    (stageRoom).safe_meas ((stage).scheduled board.fit board.small hi).bound
  have h₁' := hrow.lift (T:=Q ×ˢ Q) h₁ hb (fun _ hz => hQ hz.1)
  have h₂' := hrow.lift (T:=Q ×ˢ Q) h₂ hb (fun _ hz => hQ hz.2)
  refine h₁'.transferred (F:=fun z => Uleg z.1) (G:=fun z => G z.1)
    (F':=fun z => Uleg z.2) (G':=fun z => G z.2) h₂' ?_ hκ hr hu hT
    (.of_forall fun z => hF z.1) (.of_forall fun z => hG z.2) hF' hG'
  intro u hz
  have ha := (stage).pos
  have hv := board.fit.pos hi
  have hm : 0 ≤ A^3*rad i := by positivity
  have h₃ : dist u.2 x ≤ R/10 := by
    rw [dist_comm x y] at hxy
    linarith only [hz,hR,hm,hxy,dist_nonneg (x:=u.1) (y:=x),dist_triangle u.2 y x]
  have hc := live_double board h hτ hi hk hV hH hw ht hu' hF₀ hr' hL
    (by linarith only [hm,hR]) x u h₃ hh
  have hm' := Measure.restrict_mono (Set.prod_mono hQ hQ)
    (le_refl (twins W (testing R x)))
  have hb' := hfee.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hrow.nonneg)
    (quietRate_pos κ R r).le)
  refine ((hc.mono_measure hm').mono hb').major (.of_forall fun z => ?_)
  simp only [Reading.report,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
    inner_sub_right,mul_sub,le_refl]


structure LiveTest (hi : i ≤ endIndex) (hk : k ≤ endIndex) (X : Bloc)
    (H c r Y κ R : ℝ) : Prop where
  row : HeatRows ((ν₀).restrict ((stageRoom).safe (indices i))) (Move.current board hi hk X) (board.site hi).positive Y
  price : ∃ L E : ℝ, SlotSize (board.site hi) (A^3*rad i) L E ∧
    4096*L^11*Real.sqrt E*((H+‖kinetic (forward (rad 0) w.2.1.2.1 X).2.1‖) +
      4*(Real.exp (c*A)*H)) ≤ quietRate κ R r*Y
  diameter : 20000000*(A^3*rad i) ≤ R
  padding : 20*m.dependency*A*rad i ≤ R

theorem trace_remote (h : Regime C N τ)
    (hi : i ≤ endIndex) (hk : k ≤ endIndex)
    (hV : Move.Full board X 128 H c) (hH : 0 < H)
    {r κ Y T : ℝ} (hh : LiveTest board hi hk X H c r Y κ R)
    {x y : UnitTorus} (hxy : R/240 ≤ dist x y)
    (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (hT : 0 ≤ T)
    {Uleg G : Z₀ → H₀}
    (hF : ∀ z, LocalLeg (warm_pos (board.site hi).positive) (Uleg z) x r κ (T/(board.site hi).S^2))
    (hG : ∀ z, LocalLeg (warm_pos (board.site hi).positive) (G z) y r κ (T/(board.site hi).S^2)) :
    Capped ((ν₀).restrict ((stageRoom).safe (indices i))) 128 (Move.traceEntry board hi hk X Uleg G)
      (legCost hκ T r (board.site hi).S Y R) := by
  obtain ⟨L,E,hb,hfee⟩ := hh.price
  let b := board.site hi
  have hp := b.positive
  have hL : 0 ≤ L := zero_le_one.trans hb.large
  have hh' := live_remote board h hi hk hV hH hb hh.row hh.diameter
    ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (show (2:ℝ) ≤ 4 by norm_num) (mul_nonneg (Real.exp_pos _).le hH.le)))
      (by positivity)).trans hfee)
    hxy hκ hr hu (div_nonneg hT (sq_nonneg _))
    (Uleg:=Uleg) (G:=G) (.of_forall hF) (.of_forall hG)
  have he : b.base^2 ≤ b.S^2 := by
    apply pow_le_pow_left₀ b.base_pos.le
    rw [b.base_eq]
    linarith only [Real.add_one_le_exp (-b.S)]
  exact (scale_result hp he hh').mono (legCost_one hp hr hκ hh.row.nonneg T R)

theorem trace_nearby
    (h : Regime C N τ) (hτ : 0 < τ) (hi : i ≤ endIndex) (hk : k ≤ endIndex)
    (hV : Move.Full board X 128 H c) (hH : 0 < H)
    (hw : w ∈ Plate β J A) {r Uleg₀ : ℝ} (ht : rad k ≤ r)
    (hu' : (stage).grid.t (indices i) ≤ r^2)
    (hF₀ : nearThreshold m (blend) M ≤ Uleg₀) (hr' : Cubic.Warm.zone N Uleg₀ τ (r^2) ≤ R)
    {κ Y T : ℝ} (hh : LiveTest board hi hk X H c r Y κ R)
    {x y : UnitTorus} (hxy : dist x y ≤ R/240)
    (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (hT : 0 ≤ T)
    {Uleg G : Z₀ → H₀} {Q : Set Z₀} (hQ : Q ⊆ (stageRoom).safe (indices i))
    (hF : ∀ z, LocalLeg (warm_pos (board.site hi).positive) (Uleg z) x r κ (T/(board.site hi).S^2))
    (hG : ∀ z, LocalLeg (warm_pos (board.site hi).positive) (G z) y r κ (T/(board.site hi).S^2))
    (hF' : ∀ᵐ z ∂(twins W (testing R x)).restrict (Q ×ˢ Q), LocalLeg
      (warm_pos (board.site hi).positive) (Uleg z.1 - Uleg z.2) x r κ (T/(board.site hi).S^2 * quietRate κ R r))
    (hG' : ∀ᵐ z ∂(twins W (testing R x)).restrict (Q ×ˢ Q), LocalLeg
      (warm_pos (board.site hi).positive) (G z.1 - G z.2) y r κ (T/(board.site hi).S^2 * quietRate κ R r)) :
    Capped ((twins W (testing R x)).restrict (Q ×ˢ Q)) 128
      (fun z => Move.traceEntry board hi hk X Uleg G z.1 - Move.traceEntry board hi hk X Uleg G z.2)
      (2*legCost hκ T r (board.site hi).S Y R) := by
  obtain ⟨L,E,hb,hfee⟩ := hh.price
  let b := board.site hi
  have hp := b.positive
  have hq := live_nearby board h hτ hi hk hV hH hw
    (ht.trans_eq (Real.sqrt_sq hr.le).symm) hu' hF₀ hr' hh.padding hb hh.row
    hh.diameter hfee hxy hκ hr hu (div_nonneg hT (sq_nonneg _)) hQ hF hG hF' hG'
  have he : b.base^2 ≤ b.S^2 := by
    apply pow_le_pow_left₀ b.base_pos.le
    rw [b.base_eq]
    linarith only [Real.add_one_le_exp (-b.S)]
  simp only [← mul_sub] at hq
  unfold Move.traceEntry
  simp only [← mul_sub]
  exact (scale_result hp he hq).mono (legCost_two hp hr hκ T Y R).le


theorem shape_guard_ready (q : Plan β) (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] (a : LensCharges q) (c D : ℝ) :
    ∀ᶠ A in atTop,
    ∀ {P : ProbabilityMeasure Ω} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ ψ : UnitTorusMollifier} {B : ℝ} {m : Method q.setup}
      {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {w : Input} {N θ M : ℝ} (d : Board (F.pinned r₀) w N θ M),
      ReadySwitch (F.pinned r₀) → m.dependency ≤ A →
      ∀ {i k : ℕ} (hi : i ≤ Tangent.Radii.count N A θ)
        (hk : k ≤ Tangent.Radii.count N A θ) {X : Bloc} {H Y r R : ℝ},
      Move.Full d X 128 H c → 0 < H → H ≤ Y →
      HeatRows ((Seed.product P : Measure (ℕ → Ω)).restrict (d.room.self_of_nhds.safe (level (F.pinned r₀) N θ i)))
        (Move.current d hi hk X) (d.site hi).positive Y →
      A^32*Tangent.Radii.radius N A θ i ≤ r → r ≤ R → R ≤ D*A*r →
      LiveTest d hi hk X H c r Y a.κ R := by
  obtain ⟨γ,hγ,hs⟩ := scheduled_slot q Ω
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3:ℝ) (1/100)
    (by norm_num)).const_mul 2304
  rw [mul_zero] at he
  filter_upwards [hs,guard_fee hγ a.hκ c D,eventually_ge_atTop (20000000:ℝ),
    he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with A hs hc hA ht P W φ ψ B m F r₀ w N θ M d hR hd i k hi hk X H Y r R
      hv hH hY hy hr hr' hu
  let s := F.pinned r₀
  let f := Tangent.Radii.radius N A θ
  have hp : 0 < f i := d.fit.pos hi
  have ha := s.pos
  have hy' : 1 ≤ A := by linarith only [hA]
  have hb : 20000000*(A^3*f i) ≤ R := by
    refine le_trans ?_ (hr.trans hr')
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hA
      (pow_nonneg ha.le 3)).trans (by rw [←pow_succ']; exact pow_le_pow_right₀ hy' (by decide : 4 ≤ 32))) hp.le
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
    have hu' := (Real.log_le_iff_le_exp hp).mp (d.radius_upper hi)
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,
      show -(1/100)*A = -A/100 by ring] at ht
    linarith only [ht,mul_le_mul_of_nonneg_left hu' (pow_nonneg ha.le 3)]
  have hj := s.scheduled d.fit d.small hi
  have hs' := hs d.room.self_of_nhds hj.bound hj.arc hR hl
  change SlotSize (d.site hi) (A^3*Real.exp (Real.log (f i))) _ _ at hs'
  rw [Real.exp_log hp] at hs'
  refine ⟨_,_,hs',hc ((by positivity : 0 < A^32*f i).trans_le hr)
    hu hH hY ?_⟩
  let v := forward (f 0) w.2.1.2.1 X
  exact (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans
    ((norm_fst_le v.2).trans ((norm_snd_le v).trans hv.1)))


end ShapeGauges
end Critical.Shield.Method.Vary
end
