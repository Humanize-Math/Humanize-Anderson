import PaperAlignment.ShapeSolveRemote
import PaperAlignment.ShapeSolveSolo
import Critical.TangentSlotNearMix
import PaperAlignment.ShapeSolveEarlyWindow
import Critical.TangentSlotNearMature

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveMixOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance solveMixSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solveMixBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Shot.Thermal Shot.Backheat
open scoped Classical
open Shot
local notation "Z₀" => (ℕ → Ω)
local notation "Dᵣ" => UnitTorusDomain
local notation "sizeᵢ" => A^3*(rad i)

variable {μ : Measure (ℕ → Ω)}
theorem live_regroup (hi : i ≤ endIndex) (hk : k ≤ endIndex)
    (X : Bloc) (hl : l ≤ (stage).grid.k) {t : ℝ} (ht : t ∈ (stage).grid.arc l) (p : Ends)
    {z : Z₀} (hz : z ∈ (stageRoom).safe l) :
    let a := (stageRoom).contact hl ht
    let b := board.site hi
    let f := fun x z => returned a b z (markedSource a x)
    kept board hk X hl ht p z =
      Move.traceEntry board hi hk X (f p.1) (f p.2) z -
      changeJet a (Move.force board hi hk X) (totalMotion board hk X l) p z := by
  intro a b f
  let v := forward (rad 0) w.2.1.2.1 X
  have he := Shot.restart a b z (a.principal.trans ((congrArg RealAxis.HeatSymbol.D (show a.a = b.a by unfold a b Board.site Room.contact; rfl)).trans b.principal.symm)) v.2.1
    (totalMotion board hk X l z) (Move.force board hi hk X z) (markedSource a p.1) (markedSource a p.2)
  rw [Shot.entry] at he
  erw [←Move.current_eq board hi hk X z] at he
  rw [kept_eq,Set.indicator_of_mem hz]
  unfold shapeSlot
  exact he

theorem live_change
    (hi : i ≤ endIndex) (hk : k ≤ endIndex)
    (hv : Move.Full board X 128 H c)
    (hil : indices i ≤ l)
    (hl : l ≤ (stage).grid.k) {t : ℝ} (ht : t ∈ (stage).grid.arc l) (p : Ends)
    {T γ : ℝ}
    (hp : ∀ z x, InBall ((stageRoom).contact hl ht) z x A T γ)
    (hμ : μ ≤ ν₀)
    (hr : ∀ᵐ z ∂μ, z ∈ (stageRoom).safe l ∧
      Rest (stageRoom) (indices i) l p.2 (A^2*Real.exp t) z) :
    let a := (stageRoom).contact hl ht
    Capped μ 128 (changeJet a (Move.force board hi hk X) (totalMotion board hk X l) p)
      ((T/a.S)^2*Real.exp (-(γ*A^2))*(4*Real.exp (c*A)*H)) := by
  intro a
  obtain ⟨Y,hY,hy⟩ := (hv.supplied128 hk hl).sub (Move.live_force board hv hi hk) (by decide)
  have hc : 0 ≤ (T/a.S)^2*Real.exp (-(γ*A^2)) := by positivity
  have hb : 4*Real.exp (c*A)*H = 2*(Real.exp (c*A)*H) + 2*(Real.exp (c*A)*H) := by ring
  rw [hb]
  refine ((hY.capped.mono_measure hμ).weighted hc ?_)
  filter_upwards [hr,ae_mono hμ hy,ae_mono hμ
      (Move.near_quiet board (sensor_jets W (blend) m B) board.sensor_signals hil hl hk X p.2 (A^2*Real.exp t))] with z hz hyz hf
  let D := totalMotion board hk X l z - Move.force board hi hk X z
  obtain ⟨v,hv',he⟩ := (hp z p.2).2
  rw [show -((stageRoom).contact hl ht).s = t from neg_neg _] at hv'
  have he₁ : D (v:H₀) = 0 := by
    unfold D
    rw [ContinuousLinearMap.sub_apply,←Move.live_supplied board,(hf hz.1 hz.2 v hv').2,sub_self]
  have hD : ‖D‖ ≤ ‖Y z‖ :=
    hyz.trans (by rw [Real.norm_eq_abs]; exact le_abs_self _)
  have he₂ := D.le_opNorm (a.G z (markedSource a p.2)-(v:H₀))
  rw [map_sub,he₁,sub_zero] at he₂
  unfold changeJet
  have h₁ := (hp z p.1).1
  refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ((mul_le_mul h₁
    (he₂.trans (mul_le_mul hD he (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)
      ((norm_nonneg _).trans h₁)).trans_eq ?_)
  unfold a
  ring


theorem live_approx
    (hi : i ≤ endIndex) (hk : k ≤ endIndex)
    (hv : Move.Full board X 128 H c)
    (hr : ReadySwitch (stage)) (hβ : 1/β ≤ Real.exp A)
    (hil : indices i ≤ l)
    (hl : l ≤ (stage).grid.k) {t : ℝ} (ht : t ∈ (stage).grid.arc l) (p : Ends)
    (hxy : dist p.1 p.2 ≤ A^3*Real.exp t/2) (hu : Real.exp t ≤ 1)
    {D T γ ε L κ : ℝ} (hD : 0 ≤ D) (hg : 0 < γ) (hL : 0 ≤ L) (hκ : 0 < κ)
    (hp : ∀ z x, InBall ((stageRoom).contact hl ht) z x A T ε)
    (hf : ∀ x z, LocalLeg (warm_pos (board.site hi).positive)
      (cooled ((stageRoom).contact hl ht) (board.site hi) x z) x (Real.exp t) κ (L/(board.site hi).S^2))
    (hpatch : ∀ {x z}, Rest (stageRoom) (indices i) l x (A^2*Real.exp t) z →
      let a := (stageRoom).contact hl ht
      let b := board.site hi
      ‖returned a b z (markedSource a x) - cooled a b x z‖ ≤
        D*A/b.S^2*Real.exp (-(γ*A^2))) :
    let a := (stageRoom).contact hl ht
    let b := board.site hi
    let Q := board.calm (indices i) l p.1 t
    Capped ((ν₀).restrict Q) 128 (fun z => kept board hk X hl ht p z -
      Move.traceEntry board hi hk X (cooled a b p.1) (cooled a b p.2) z)
      (liveError A c H (D+L) γ T ε b.S a.S) := by
  intro a b Q
  let f := fun x z => returned a b z (markedSource a x)
  have hQ : MeasurableSet Q := board.calm_measured _ hl _ _
  have hm : (ν₀).restrict Q ≤ ν₀ := Measure.restrict_le_self
  have hh (x : UnitTorus) (hx : dist x p.1 ≤ A^3*Real.exp t/2) :
      ∀ᵐ z ∂(ν₀).restrict Q, ‖cooled a b x z‖ ≤ (D+L)*A/b.S^2 ∧
        ‖f x z - cooled a b x z‖ ≤ (D+L)*A/b.S^2*Real.exp (-(γ*A^2)) := by
    filter_upwards [ae_restrict_mem hQ] with z hz
    have ha := (stage).pos
    have hh := hpatch (board.calm_shift hx hz)
    constructor
    · exact ((hf x z).bound (Real.exp_pos _) hu hκ.le).trans (div_le_div_of_nonneg_right
        ((le_add_of_nonneg_left hD).trans (le_mul_of_one_le_right (add_nonneg hD hL)
          (by linarith only [(stage).large]))) (sq_nonneg _))
    exact hh.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) ha.le) (sq_nonneg _))
      (Real.exp_pos _).le)
  have hp₁ := hh p.1 (by rw [dist_self];have := (stage).pos;positivity)
  have hp₂ := hh p.2 (by rw [dist_comm]; exact hxy)
  have hc := hv.live_dist hi hk hr hβ hg hm (F:=f p.1) (G:=f p.2)
    (F':=cooled a b p.1) (G':=cooled a b p.2) hp₁ hp₂
  have ht' := live_change board  hi hk hv hil hl ht p hp hm
    ((ae_restrict_mem hQ).mono fun _ hz => ⟨hz.1,board.calm_shift
      ((dist_comm _ _).le.trans hxy) hz⟩)
  refine (hc.sub ht' (by decide)).major ?_
  filter_upwards [ae_restrict_mem hQ] with z hz
  rw [live_regroup board hi hk X hl ht p hz.1]
  exact le_of_eq (congrArg norm (sub_right_comm _ _ _))


theorem live_mix
    (h : Regime C N τ) (hτ : 0 < τ) (hi : i ≤ endIndex) (hk : k ≤ endIndex)
    (hv : Move.Full board X 128 H c) (hH : 0 < H)
    (hr : ReadySwitch (stage)) (hβ : 1/β ≤ Real.exp A)
    (hw : w ∈ Plate β J A) (hil : indices i ≤ l)
    (hl : l ≤ (stage).grid.k) {t Uleg Y : ℝ} (ht : t ∈ (stage).grid.arc l)
    (hp : Alarm.Thermal.Slender t) (hk' : rad k ≤ Real.exp t)
    (hF : nearThreshold m (blend) M ≤ Uleg) (hr' : Cubic.Warm.zone N Uleg τ (radiusTime t) ≤ R)
    (a : LensCharges q) (hb : 4*(board.site hi).S ≤ (Real.exp t)^2)
    (hh : LiveTest board hi hk X H c (Real.exp t) Y a.κ R)
    (p : Ends) (hxy : dist p.1 p.2 ≤ A^3*Real.exp t/2)
    (he : ∀ᵐ z ∂twins W (testing R p.1),
      z.1 ∈ board.calm (indices i) l p.1 t → z.2 ∈ board.calm (indices i) l p.1 t →
      ∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) p.1) →
        (stage).potentialAt l w z.1 (v:H₀) = (stage).potentialAt l w z.2 (v:H₀)) :
    let Q := board.calm (indices i) l p.1 t
    let V := kept board hk X hl ht p
    let B₀ := transferCost a A c H (board.site hi).S t Y R
    (2*R ≤ dist p.1 p.2 → Capped ((ν₀).restrict Q) 4 V B₀) ∧
    Capped ((twins W (testing R p.1)).restrict (Q ×ˢ Q)) 4 (fun z => V z.1 - V z.2)
      (2*B₀) := by
  intro Q V B₀
  let b := board.site hi
  let a' := (stageRoom).contact hl ht
  let f := cooled a' b
  let g := Move.traceEntry board hi hk X (f p.1) (f p.2)
  have hQ : MeasurableSet Q := board.calm_measured _ hl _ _
  have hQ' : Q ⊆ (stageRoom).safe (indices i) := board.calm_safe hil _ _
  have hR : 0 ≤ R := by
    have := (stage).pos
    have := board.fit.pos hi
    exact le_trans (by positivity) hh.diameter
  have hr₀ := Real.exp_pos t
  have ht₀ : a'.S = (Real.exp t)^2 := by
    change RealAxis.HeatSymbol.time (-t) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
  have hb' : b.S ≤ a'.S := by unfold b; linarith only [ht₀,hb,(board.site hi).positive]
  have hj := (stage).scheduled board.fit board.small hi
  have hu : (stage).grid.t (indices i) ≤ (Real.exp t)^2 := by
    have hv := ((stage).grid.onArc hj.bound hj.arc).before
    change (stage).grid.t (indices i) ≤ (board.site hi).S at hv
    exact hv.trans (hb'.trans_eq ht₀)
  obtain ⟨hl₁,hl₂⟩ := a.legs (stageRoom) hj.bound hl hj.arc ht hp (hb.trans_eq ht₀.symm)
  have h₀' := live_approx board  hi hk hv hr hβ hil hl ht p hxy hp.1 a.hD a.hγ
    a.hL a.hκ (a.shell (stageRoom) hl ht hp) hl₁
    (fun {_ _} hz => a.patch (stageRoom) hil hl hj.arc ht hp hz hb')
  let B₁ := legCost a.hκ a.L (Real.exp t) b.S Y R
  change Capped ((ν₀).restrict Q) 128 (fun z => V z - g z)
    (liveError A c H (a.D+a.L) a.γ a.T a.ε b.S a'.S) at h₀'
  rw [ht₀] at h₀'
  have remote (hxy' : R/240 ≤ dist p.1 p.2) : Capped ((ν₀).restrict Q) 128 g B₁ :=
    (trace_remote board h hi hk hv hH hh hxy' a.hκ hr₀ hp.1 a.hL
      (Uleg:=f p.1) (G:=f p.2) (hl₁ p.1) (hl₁ p.2)).mono_measure
      (Measure.restrict_mono hQ' le_rfl)
  have h₁ := Twin.first ν₀ (OffBall.rawInfo W (testing R p.1)).le
  have h₂ := Twin.second ν₀ (OffBall.rawInfo W (testing R p.1)).le
  refine ⟨fun hxy' => joined_single hQ h₀' (remote (by linarith only [hR,hxy'])),
    joined_twins h₁ h₂ hQ h₀' ?_⟩
  rcases le_total (R/240) (dist p.1 p.2) with hf | hf
  · exact cap_on_twins h₁ h₂ hQ (remote hf)
  have tr (x : UnitTorus) (hx : dist p.1 x ≤ R/240) :
      ∀ᵐ z ∂(twins W (testing R p.1)).restrict (Q ×ˢ Q), LocalLeg
        (warm_pos b.positive) (f x z.1 - f x z.2) x (Real.exp t) a.κ
          (a.L/b.S^2 * quietRate a.κ R (Real.exp t)) := by
    filter_upwards [ae_restrict_of_ae he,ae_restrict_mem (hQ.prod hQ)] with z hz hz'
    exact hl₂ hR hx (hz hz'.1 hz'.2)
  exact trace_nearby board h hτ hi hk hv hH hw hk' hu hF hr' hh hf a.hκ hr₀
    hp.1 a.hL (Uleg:=f p.1) (G:=f p.2) hQ' (hl₁ p.1) (hl₁ p.2)
      (tr _ (by rw [dist_self]; positivity)) (tr _ hf)


end ShapeGauges
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveMatureOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance solveMatureSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solveMatureBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Shot.Thermal Shot.Backheat
open scoped Classical
open Shot
local notation "Z₀" => (ℕ → Ω)
local notation "Dᵣ" => UnitTorusDomain
local notation "sizeᵢ" => A^3*(rad i)
def EarlierBudget (X : Bloc) (hj : j < endIndex) (H η : ℝ) : Prop :=
  let i := j-(pdepth τ 32+1)
  let hi := (Nat.sub_le _ _ : i ≤ j).trans hj.le
  ∀ p : Ends, Capped ((ν₀).restrict ((stageRoom).safe (indices i))) 128
    (fun z => Reading.report (board.site hi).positive (Move.current board hi (lagged hj) X z) p)
    (Real.exp (η*N^(τ/2))*H)

/-- The quiet comparison farther up the mesh depends on just one absolute
moment at the earlier radius. The allowed growth is smaller than the
spatial decay already earned by the separation condition. -/
theorem mature_window (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (a : LensCharges q)
    (hτ : 0 < τ) (c D : ℝ) :
    ∀ᶠ N in atTop, ∀ {A M J F' C H g ρ : ℝ} {w : Input} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape}
      (board : Board (F.pinned r₀) w N τ M), Regime C N τ → w ∈ Plate β J A →
      1 ≤ g*A → 0 < H → 1 ≤ F' → nearThreshold m (TwoLoop.Return.FinitePart.segment φ ψ r₀.val r₀.property) M ≤ F' → ρ ≤ a.κ/6000 →
      ∀ {X : Bloc} {j : ℕ}, ∀ hj : j < Tangent.Radii.count N A τ,
      pdepth τ 32 < j → Move.Full board X 128 H c → EarlierBudget board X hj H (a.κ/12000) →
      SilentTests board X hj g H ρ F' D := by
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (shape_guard_ready q Ω a c D)
  obtain ⟨A₁,h₁'⟩ := eventually_atTop.1 (shape_switch_ready W φ ψ m B)
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop A₁,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (1/β),eventually_ge_atTop (2*(max φ.radius ψ.radius)),
    eventually_ge_atTop m.d.φ.radius,eventually_ge_atTop m.dependency,
    eventually_ge_atTop (Real.exp 2 * (8*(2+1+B+1))),
    eventually_ge_atTop (2*D),eventually_ge_atTop (200*Real.pi),
    transfer_budget a hτ (biasSteps τ) c]
    with N hn₀ hn₁ hn hN hφ hm ha hB hD hπ hc A M J F' C H g ρ w F r₀ board h hw
      hg hH hF hF' hρ X j hj hj' hv ht
  intro l hl t hx hu hl₁ p hp
  let i := j-(pdepth τ 32+1)
  have hij := Nat.sub_le j (pdepth τ 32+1)
  have hi := hij.trans hj.le
  have hn' := board.fit.low
  have hr := h₁' A (hn₁.trans hn') F r₀
  have hβ : 1/β ≤ Real.exp A := (hN.trans hn').trans (by linarith only [Real.add_one_le_exp A])
  obtain ⟨hl',hi',he,hgap,hb,hb',hu'⟩ := board.old_lag h hj hj' (i:=i) rfl hij hl hu
  have hA := hn.trans hn'
  have ha' := (F.pinned r₀).pos
  have hd' : D*A*Real.exp t ≤ A^3*Real.exp t/2 := by
    have hh := mul_le_mul_of_nonneg_right (hD.trans hn') ha'.le
    have hh' : 2*(D*A) ≤ A^3 := by
      linarith only [hh,pow_le_pow_right₀ hA (by decide : 2 ≤ 3)]
    linarith only [mul_le_mul_of_nonneg_right hh' (Real.exp_pos t).le]
  have hsmall : Alarm.Thermal.Slender t := by
    have hs' := hu.2.trans (board.radius_upper hj)
    have hπ' := hπ.trans hn'
    refine ⟨Real.exp_le_one_iff.mpr (by linarith only [hs',ha']),?_⟩
    rw [←le_div_iff₀ (Real.exp_pos t),one_div,←Real.exp_neg]
    linarith only [hπ',hs',Real.add_one_le_exp (-t)]
  have hs₀ : (board.site hi).S⁻¹ ≤ Real.exp A^6 := by
    have hh := (F.pinned r₀).scheduled board.fit board.small hi
    have hh' := hr.2.2 board.room.self_of_nhds hh.bound hh.arc
    change (RealAxis.HeatSymbol.time (-(Real.log (Tangent.Radii.radius N A τ i))))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact hh'.start
  let Y := Real.exp (a.κ/12000*N^(τ/2))*H
  have hY : H ≤ Y := by
    have := a.hκ
    exact le_mul_of_one_le_left hH.le (Real.one_le_exp_iff.mpr (by positivity))
  have hm' := hH.le.trans hY
  have hrow : HeatRows ((Seed.product P : Measure (ℕ → Ω)).restrict
      (board.room.self_of_nhds.safe (level (F.pinned r₀) N τ i))) (Move.current board hi (lagged hj) X)
      (board.site hi).positive Y :=
    ⟨(Move.live_mem board hi (lagged hj) X).1,hm',ht⟩
  let V := kept board (lagged hj) X hl₁ hx p
  let Q := board.calm (nearFace (F.pinned r₀) N τ j) l p.1 t
  let pay := insertionRate N*g^2*H/(radiusTime t)^3/8
  have prove (R : ℝ) (hz : Cubic.Warm.zone N F' τ (radiusTime t) ≤ R)
      (hr' : R < D*A*Real.exp t) :
      (2*R ≤ dist p.1 p.2 → Capped ((Seed.product P : Measure (ℕ → Ω)).restrict Q) 4 V
        (pay*Cubic.Warm.loss N ρ F' (radiusTime t) R)) ∧
      Capped ((twins W (testing R p.1)).restrict (Q ×ˢ Q)) 4 (fun z => V z.1 - V z.2)
        (pay*Cubic.Warm.loss N ρ F' (radiusTime t) R/4) := by
    have hR := narrow_zone hτ (Real.exp_pos t) hn hF hz
    have hR' : R ≤ A^3*Real.exp t := by linarith only [hR,Real.exp_pos t,hr',hd']
    have hv' := h₀' A (hn₀.trans hn') board hr (ha.trans hn') hi (lagged hj) hv hH hY hrow
      hgap hR hr'.le
    have he' := near_clear board h hτ (Nat.sub_le j 1) X hw hj hl.1 hl' hu.1 hx hF'
      hz hR' ((hB.trans hn').trans (le_self_pow₀ hA (by decide : (2:ℕ) ≠ 0)))
      (hφ.trans hn') (hm.trans hn') (ha.trans hn') p.1
    rw [he] at he'
    obtain ⟨hq,hq'⟩ := live_mix board h hτ hi (lagged hj) hv hH hr hβ hw hi' hl₁
      hx hsmall hu' hF' hz a hb hv' p (hp.trans hd') (he'.mono fun _ hz h₁ h₂ v h' =>
        (hz h₁.1 h₂.1 h₁.2 h₂.2 v h').1)
    have hs'' : (board.site hi).S ≤ Real.exp t^2 := by linarith only [hb,(board.site hi).positive]
    have hq₀ := hc hn hn' board.fit.high hg hH.le (board.site hi).positive hsmall.1 hs'' hs₀ hb'
      hm' le_rfl hF hρ hz
    change transferCost a A c H (board.site hi).S t Y R ≤ pay*Cubic.Warm.loss N ρ F' (radiusTime t) R/8 at hq₀
    unfold Q
    rw [he]
    refine ⟨fun hxy => (hq hxy).mono ?_,hq'.mono ?_⟩
    · have hq₁ := (hq hxy).pos
      linarith only [hq₀,hq₁]
    linarith only [hq₀]
  exact ⟨fun R hz hr' => (prove R hz hr').1,fun R hz hr' => (prove R hz hr').2⟩


end ShapeGauges
end Critical.Shield.Method.Vary
end
