import PaperAlignment.ShapeMovedFull
import PaperAlignment.ShapeMovedSubtract
import PaperAlignment.ShapeSolveSpatial
import Critical.SpatialRestartReadPair

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedReadOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedReadSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedReadBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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

open Alarm.OffBall.Collar
variable {ℓ : ℕ} {ρ : ℝ}
local notation "localCost" => m.cost F.grid (⌊A⌋₊:ℝ) j
local notation "cost₀" => m.cost F.grid (⌊A⌋₊:ℝ) i
local notation "size" => 15*(M*Real.log N)*rad j

include hw in
theorem inputJet_prefix (hj : j < F.grid.k) (σ : ℝ) (X : Bloc)
    (x : UnitTorus) {r R : ℝ} (hr : 0 < r + localCost)
    (hu : 2*(r + localCost) + 2*m.padding (ρ₀) h.data.i F.grid j ≤ R)
    (hs : SharedPrefix W ℓ (testing R x) μ) (hl : j < ℓ) :
    ∀ᵐ p ∂μ, p.1 ∈ h.safe j → p.2 ∈ h.safe j →
      ∀ f : UnitTorusL2, Inside f x r →
      inputJet h σ X j p.1 f = inputJet h σ X j p.2 f := by
  let v := arcDirectionAt σ w.2.1.2.1 X
  have hv : v.1 = 0 := rfl
  obtain ⟨t,b,ht,ht',hb,hb'⟩ := angular_ray hw v X.1
  let a := fun k => w + t k • v
  have hc : Chord t (fun k => (b k).val) (fun _ => r₀.val) r₀.val X.1 := by
    rw [show (fun k => (b k).val) = (fun k => r₀.val + t k • X.1) from funext hb]
    exact Chord.directional _ (.of_forall ht) ht' tendsto_const_nhds
  have ha : Chord t a (fun _ => w) w v :=
    Chord.directional _ (.of_forall ht) ht' tendsto_const_nhds
  have he (k) : (a k).1 = w.1 := by simp [a,hv]
  have hd := shape_velocity (rᵦ := fun _ => r₀) h hb' (fun _ => h) he (fun _ => rfl) hc ha hj.le
  have he' (n) : m.padding (segment φ ψ (b n).val (b n).property) (hb' n).data.i F.grid j =
      m.padding (ρ₀) h.data.i F.grid j := by
    have hs : (hb' n).data.i.ε = h.data.i.ε := by
      exact (record_scale (hb' n).pos (a n).2.1).trans
        ((congrArg (fun r : ℝ => Real.exp (-(-r))) (he n)).trans (record_scale h.pos w.2.1).symm)
    unfold Method.padding
    rw [hs]
    rfl
  have hp : 0 ≤ m.padding (ρ₀) h.data.i F.grid j := by
    unfold Method.padding
    exact le_trans (mul_nonneg h.data.i.positive.le (ρ₀).radius_nonneg) (le_max_left _ _)
  filter_upwards [hs.left.quasiMeasurePreserving.ae hd,
    hs.right.quasiMeasurePreserving.ae hd,h.read_match hj x hr
      (show 2*(r + localCost) + m.padding (ρ₀) h.data.i F.grid j ≤ R by linarith only [hu,hp]) hs hl,
    ae_all_iff.mpr (fun n => (hb' n).read_match hj x hr
      (show 2*(r + localCost) + m.padding (segment φ ψ (b n).val (b n).property)
        (hb' n).data.i F.grid j ≤ R by rw [he']; linarith) hs hl)] with p ha' hq h₀ hg
  intro hu hv f hf
  have h₁ := (ContinuousLinearMap.apply ℂ UnitTorusL2 f).continuous.continuousAt.tendsto.comp
    (ha' hu).vel
  have h₂ := (ContinuousLinearMap.apply ℂ UnitTorusL2 f).continuous.continuousAt.tendsto.comp
    (hq hv).vel
  refine tendsto_nhds_unique (h₁.congr fun n => ?_) h₂
  simp only [Function.comp_apply,ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply]
  rw [h.match_potential h₀ hf,(hb' n).match_potential (hg n) hf]

theorem read_spots {δ : ℝ} (hk : k ≤ endIndex) (X : Bloc)
    (hi : i < (stage).grid.k) (hw : w ∈ Plate β J A) (nh : Tangent.Radii.window N M+2*annulus N τ+1 ≤ δ/2)
    (hφ : 2*(ρ₀).radius ≤ δ/2) (hm' : m.d.φ.radius ≤ δ/2)
    (hn : ∀ a : Fin k, R + δ/lattice N A τ k a + δ/2/lattice N A τ k a ≤ ρ)
    (x : UnitTorus) (hu : SharedPrefix W ℓ (Metric.closedBall x ρ) μ)
    (hl : ∀ a : Fin k, level (stage) N τ a ≤ ℓ) (t : UnitTorus) {p : Links N A τ k} (hp : p ∈ (board.pairs hk).active) :
    let V := (shapeMotion board hk X).perturb
    ∀ᵐ z ∂μ, ∀ b ≤ i, ∀ y, dist y x ≤ R →
      (stageRoom).bareSpot (π₀) b (V.term t p z.1 - V.term t p z.2) y = 0 := by
  intro V
  by_cases he : dist x (place p.1 t) + δ/2/lattice N A τ k p.1.1.1 ≤ ρ
  · have hh : ∀ᵐ z ∂μ, V.term t p z.1 = V.term t p z.2 :=
      Lattice.saved_edge hu (board.grids hk) (shapeMotion board hk X).measures
        (fun a => level (stage) N τ a) hl
        (fun a => ((stage).scheduled board.fit board.small (a.isLt.le.trans hk)).denominator (stageRoom))
        (fun a => ((stage).scheduled board.fit board.small (a.isLt.le.trans hk)).denominator_lower (stageRoom))
        t p hp nh he
    filter_upwards [hh] with z hz b hb y hy
    rw [hz,sub_self]
    simp only [Room.bareSpot,map_zero]
    rfl
  let B := (board.pairs hk).stencil (endLevel)
  let Y := (shapeMotion board hk X).measures
  have far : ∀ᵐ z ∂ν₀, ∀ b ≤ i, ∀ y, dist y x ≤ R →
      (stageRoom).bareSpot (π₀) b (V.term t p z) y = 0 := by
    filter_upwards [(Y.realize W B).identity p.1 t] with z hz
    intro b hb y hy
    let c := (stageRoom).channels b (Fin.last b)
    have hm : p ∉ Lattice.hits (lattice N A τ k) (annulus N τ) y t (δ) := by
      intro hu
      have hu' := (Finset.mem_filter.mp hu).2
      have h₁ := dist_triangle x y (place p.1 t)
      rw [dist_comm x y] at h₁
      have hh := h₁.trans_lt (add_lt_add_of_le_of_lt hy hu')
      exact he ((add_le_add_right hh.le _).trans (hn p.1.1.1))
    obtain ⟨hf,hu⟩ := Lattice.far (level:=fun a => level (stage) N τ a)
      (board.grids hk) (endLevel) b c y t nh
      (board.near_channel hk hw hφ hm' (hb.trans hi.le) (Fin.last b)) p hp hm
    let g : c.signal →ₗ[ℝ] ℝ :=
      {toFun := fun u => u.val y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl}
    let T := c.lift.comp ((π₀) b)
    have hh : g (T (V.h t p.2)) = 0 := hf
    have hv : g (T (V.primitive t p.1 z)) = 0 := by
      change g (T ((Y.realize W B).U p.1 t z)) = 0
      rw [hz]
      exact hu _
    change g (T (V.term t p z)) = 0
    simp only [Motion.term,map_smul,map_sub,hh,hv,smul_zero,sub_zero]
  filter_upwards [hu.left.quasiMeasurePreserving.ae far,
    hu.right.quasiMeasurePreserving.ae far] with z h₁ h₂ b hb y hy
  let c := (stageRoom).channels b (Fin.last b)
  let T := c.signal.subtypeL.comp (c.lift.comp ((π₀) b))
  have heq : T (V.term t p z.1) y = T (V.term t p z.2) y :=
    (h₁ b hb y hy).trans (h₂ b hb y hy).symm
  change T (V.term t p z.1 - V.term t p z.2) y = 0
  rw [map_sub,ContinuousMap.sub_apply,heq,sub_self]



theorem read_directions {δ : ℝ} (hk : k ≤ endIndex) (X : Bloc)
    (hi : i < (stage).grid.k) (hw : w ∈ Plate β J A) (nh : Tangent.Radii.window N M+2*annulus N τ+1 ≤ δ/2)
    (hφ : 2*(ρ₀).radius ≤ δ/2) (hm : m.d.φ.radius ≤ δ/2)
    (hn : ∀ a : Fin k, R + δ/lattice N A τ k a + δ/2/lattice N A τ k a ≤ ρ)
    (x : UnitTorus) (hu : SharedPrefix W ℓ (Metric.closedBall x ρ) μ)
    (hl : ∀ a : Fin k, level (stage) N τ a ≤ ℓ) :
    let V := (shapeMotion board hk X).perturb
    ∀ᵐ z ∂μ, ∀ b ≤ i, ∀ y, dist y x ≤ R →
      (stageRoom).bareSpot (π₀) b (V.average volume z.1 - V.average volume z.2) y = 0 := by
  intro V
  let G := {u : D₀ | ∀ b ≤ i, ∀ y, dist y x ≤ R → (stageRoom).bareSpot (π₀) b u y = 0}
  let T (b : ℕ) (y : UnitTorus) :=
    let c := (stageRoom).channels b (Fin.last b)
    (ContinuousMap.evalCLM ℝ y).comp
      (c.signal.subtypeL.comp (c.lift.comp ((π₀) b)))
  let TS := {p : D₀ →L[ℝ] ℝ | ∃ b ≤ i, ∃ y, dist y x ≤ R ∧ p = T b y}
  have ht : ∀ u, u ∈ G ↔ ∀ p ∈ TS, p u = 0 := by
    intro u
    constructor
    · rintro h _ ⟨b,hb,y,hy,rfl⟩
      exact h b hb y hy
    intro h b hb y hy
    exact h _ ⟨b,hb,y,hy,rfl⟩
  exact local_average_step (ξ := (volume : Measure UnitTorus)) hu.left
    hu.right V (board.pairs hk).active (fun _ => rfl)
    ((shapeMotion board hk X).measures.measured_raw W ((board.pairs hk).stencil (endLevel)))
    (term_integrable board hk X) G (board.guard_closed x i R)
    (fun t _ hp => read_spots board hk X hi hw nh hφ hm hn x hu hl t hp) TS ht

theorem read_zone (h : Regime C N τ) (hj : j < endIndex)
    (X : Bloc) (hw : w ∈ Plate β J A) (hi : i < (stage).grid.k)
    (hM : 2+2*(ρ₀).radius+2*m.d.φ.radius ≤ M*Real.log N) (x : UnitTorus)
    (hc : SharedPrefix W (level (stage) N τ j) (testing (size) x) μ) :
    let V := (shapeMotion board hj.le X).perturb
    ∀ᵐ z ∂μ, ∀ b ≤ i, ∀ y, dist y x ≤ (size)/2 →
      (stageRoom).bareSpot (π₀) b (V.average volume z.1 - V.average volume z.2) y = 0 := by
  have he := (board.grids (k:=j+1) hj).step
  have hm := m.d.φ.radius_nonneg
  have hφ := (ρ₀).radius_nonneg
  have hM' : 2 ≤ M*Real.log N := by linarith only [hm,hφ,hM]
  refine read_directions board hj.le X hi hw ?_ ?_ ?_ (board.saved_width h hj hM') x hc ?_
  · unfold Tangent.Radii.window at *
    linarith only [he,hM']
  · unfold Tangent.Radii.window at he
    linarith only [he,hm,hM,hM']
  · unfold Tangent.Radii.window at he
    linarith only [he,hφ,hM,hM']
  intro a
  exact board.level_le hj.le a.isLt.le h

theorem read_twin (hd : DecisionJets W (ρ₀) m B) (h : Regime C N τ)
    (hj : j < endIndex) (X : Bloc) (hw : w ∈ Plate β J A)
    (hi : i < (stage).grid.k) (hl : i < level (stage) N τ j)
    (hM : 2+2*(ρ₀).radius+2*m.d.φ.radius ≤ M*Real.log N)
    (x : UnitTorus)
    (hc : SharedPrefix W (level (stage) N τ j) (testing (size) x) μ)
    (hR : 0 < (size)/5+(cost₀))
    (hP : 2*((size)/5+(cost₀))+2*m.padding (ρ₀) (stageRoom).data.i (stage).grid i ≤ (size)) :
    ∀ᵐ z ∂μ,
      (∀ u : H₀, Inside u x ((size)/5) → (stage).potentialAt i w z.1 u = (stage).potentialAt i w z.2 u) ∧
      (z.1 ∈ (stageRoom).safe i → z.2 ∈ (stageRoom).safe i →
        ∀ u : H₀, Inside u x ((size)/5) →
          inputJet (stageRoom) (rₓ) X i z.1 u = inputJet (stageRoom) (rₓ) X i z.2 u ∧
          (shapeMotion board hj.le X).response i z.1 u = (shapeMotion board hj.le X).response i z.2 u) := by
  have hp : 0 ≤ m.padding (ρ₀) (stageRoom).data.i (stage).grid i := by
    unfold Method.padding
    exact le_trans (mul_nonneg (stageRoom).data.i.positive.le (ρ₀).radius_nonneg) (le_max_left _ _)
  have he := (stageRoom).read_match hi x hR (show _ ≤ (size) by linarith only [hP,hp]) hc hl
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (by linarith only [(stage).large] : 1 ≤ A)
  filter_upwards [he,inputJet_prefix (stageRoom) board.room hi (rₓ) X x hR hP hc hl,
    (stageRoom).read_rate (π₀) hi.le hc,
    read_zone board h hj X hw hi hM x hc,
    hc.left.quasiMeasurePreserving.ae ((stageRoom).frozen_zero_on (π₀) hi.le hn)]
    with z hz hjet hv hm' hs
  refine ⟨fun u h => (stageRoom).match_potential hz h,?_⟩
  intro h₃ h₄ u hf
  refine ⟨hjet h₃ h₄ u hf,?_⟩
  let V := (shapeMotion board hj.le X).perturb
  obtain ⟨_,hsafe,hn'⟩ := hd (stageRoom) hi.le
  have hgood := (stageRoom).frozenSafe_good (show z.1 ∈ (stageRoom).frozenSafe i by rw [hsafe];exact h₃)
  have he' := hs hgood (V.average volume z.1 - V.average volume z.2) x ((size)/5)
    (fun b hb y hy => hm' b hb y (hy.trans (show (size)/5+(cost₀) ≤ (size)/2 by linarith only [hP,hp]))) u hf
  rw [hn',map_sub,ContinuousLinearMap.sub_apply,sub_eq_zero] at he'
  exact he'.trans (hv hz _ u hf)


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end