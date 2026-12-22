import PaperAlignment.ShapeSolveCertified
import Critical.TangentSlotReach
import PaperAlignment.ShapeSolveZone
import Critical.MeterSensorSignals

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveSpatialOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {board} {l : ℕ} {D γ : ℝ}

include hw in
theorem inputJet_reach (hj : j < F.grid.k) (σ : ℝ) (X : Bloc) :
    ∀ᵐ z ∂ν₀, z ∈ h.safe j → Room.Reach (F.pinned r₀) j (inputJet h σ X j z) := by
  let v := arcDirectionAt σ w.2.1.2.1 X
  have hv : v.1 = 0 := rfl
  obtain ⟨t,r,ht,ht',hr,ha⟩ := angular_ray hw v X.1
  let a := fun k => w + t k • v
  have hc : Chord t (fun k => (r k).val) (fun _ => r₀.val) r₀.val X.1 := by
    rw [show (fun k => (r k).val) = (fun k => r₀.val + t k • X.1) from funext hr]
    exact Chord.directional _ (.of_forall ht) ht' tendsto_const_nhds
  have hb : Chord t a (fun _ => w) w v :=
    Chord.directional _ (.of_forall ht) ht' tendsto_const_nhds
  have he (k) : (a k).1 = w.1 := by simp [a,hv]
  filter_upwards [shape_velocity (rᵦ := fun _ => r₀)
      h ha (fun _ => h) he (fun _ => rfl) hc hb hj.le] with z hz hs
  intro x y q f g hf hg hxy
  have hu : Continuous (fun T : Op => ⟪T f,g⟫_ℂ) :=
    (continuous_id.clm_apply continuous_const).inner continuous_const
  refine tendsto_nhds_unique ((hu.tendsto _).comp (hz hs).vel) (tendsto_const_nhds.congr fun n => ?_)
  change 0 = ⟪((t n)⁻¹ • ((F.pinned (r n)).potentialAt j (a n) z -
    (F.pinned r₀).potentialAt j w z) : Op) f,g⟫_ℂ
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,← Complex.coe_smul,
    inner_smul_left,inner_sub_left]
  rw [(ha n).slot_reach hj z hf hg hxy,h.slot_reach hj z hf hg hxy,sub_zero,mul_zero]

variable (board)
theorem totalMotion_reach (hk : k ≤ endIndex) (X : Bloc) {i : ℕ} (hi : i < F.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ (stageRoom).safe i → Room.Reach (stage) i (totalMotion board hk X i z) := by
  filter_upwards [inputJet_reach (stageRoom) board.room hi (rad 0) X,
    (stageRoom).reach_noise (coord (endLevel+1)) hi] with z hz hn hs
  let u := shapeMotion board hk X
  let b := u.perturb.average (u.offset : Measure UnitTorus) z
  intro x y r f g hf hg he
  change ⟪((inputJet (stageRoom) (rad 0) X i z + scanScale X •
    (stageRoom).jointRate (coord (endLevel+1)) i z b) : Op) f,g⟫_ℂ = 0
  rw [ContinuousLinearMap.add_apply,inner_add_left,hz hs hf hg he,
    ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_left,hn b hf hg he,mul_zero,add_zero]

open Even.Pieces Alarm.OffBall.Collar
local notation "localCost" => m.cost F.grid (⌊A⌋₊:ℝ) j
local notation "blend" => segment φ ψ (Subtype.val r₀) (Subtype.property r₀)

include hw in
theorem inputJet_twin (hj : j < F.grid.k) (σ : ℝ) (X : Bloc)
    (x : UnitTorus) {r R : ℝ} (hr : 0 < r + localCost)
    (hu : 2*(r + localCost) + 2*m.padding (blend) h.data.i F.grid j ≤ R) :
    ∀ᵐ p ∂twins W (testing R x), p.1 ∈ h.safe j → p.2 ∈ h.safe j →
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
      m.padding (blend) h.data.i F.grid j := by
    have hs : (hb' n).data.i.ε = h.data.i.ε := by
      exact (record_scale (hb' n).pos (a n).2.1).trans
        ((congrArg (fun r : ℝ => Real.exp (-(-r))) (he n)).trans (record_scale h.pos w.2.1).symm)
    unfold Method.padding
    rw [hs]
    rfl
  have hp : 0 ≤ m.padding (blend) h.data.i F.grid j := by
    unfold Method.padding
    exact le_trans (mul_nonneg h.data.i.positive.le (blend).radius_nonneg) (le_max_left _ _)
  let hU := (OffBall.rawInfo W (testing R x)).le
  filter_upwards [(Twin.first ν₀ hU).quasiMeasurePreserving.ae hd,
    (Twin.second ν₀ hU).quasiMeasurePreserving.ae hd,h.twin_match hj x hr
      (show 2*(r + localCost) + m.padding (blend) h.data.i F.grid j ≤ R by linarith only [hu,hp]),
    ae_all_iff.mpr (fun n => (hb' n).twin_match hj x hr
      (show 2*(r + localCost) + m.padding (segment φ ψ (b n).val (b n).property)
        (hb' n).data.i F.grid j ≤ R by rw [he']; linarith))] with p ha' hq h₀ hg
  intro hu hv f hf
  have h₁ := (ContinuousLinearMap.apply ℂ UnitTorusL2 f).continuous.continuousAt.tendsto.comp
    (ha' hu).vel
  have h₂ := (ContinuousLinearMap.apply ℂ UnitTorusL2 f).continuous.continuousAt.tendsto.comp
    (hq hv).vel
  refine tendsto_nhds_unique (h₁.congr fun n => ?_) h₂
  simp only [Function.comp_apply,ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply]
  rw [h.match_potential h₀ hf,(hb' n).match_potential (hg n) hf]

end ShapeGauges
end Critical.Shield.Method.Vary
end
