import PaperAlignment.ShapeDriftMeter
import PaperAlignment.ShapeSolveTwins
import Critical.TangentSlotRanged
import Critical.TangentSlotProximity

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance driftThirdOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance driftThirdSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance driftThirdBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

theorem totalMotion_twin_third (h : Regime C N τ)
    (hτ : 0 < τ) (hk : k ≤ endIndex) (X : Bloc) (hw : w ∈ Plate β J A)
    (hi : i < F.grid.k) {S F' : ℝ} (ht : rad k ≤ Real.sqrt S) (hs : F.grid.t i ≤ S)
    (hF : nearThreshold m (blend) M ≤ F') (hr : Cubic.Warm.zone N F' τ S ≤ R/4)
    (hL : (20*m.dependency)*A*Real.sqrt S ≤ R) (x : UnitTorus) :
    ∀ᵐ z ∂twins W (testing R x),
      (∀ u : H₀, Inside u x (R/3) → (stage).potentialAt i w z.1 u = (stage).potentialAt i w z.2 u) ∧
      (z.1 ∈ (stageRoom).safe i → z.2 ∈ (stageRoom).safe i →
        ∀ u : H₀, Inside u x (R/3) → totalMotion board hk X i z.1 u = totalMotion board hk X i z.2 u) := by
  obtain ⟨_,hr',hp⟩ := board.near_base hw hτ hi
    ((board.fit.site_le h (Nat.zero_le k) hk).trans ht) hs hF hr
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (by linarith only [(stage).large] : 1 ≤ A)
  have hc : 0 ≤ (cost₀) := Finset.sum_nonneg fun a _ =>
    (Real.sqrt_nonneg _).trans (m.reach_large hn (Real.sqrt_pos.mpr (F.grid.pos (a+1))))
  have hb : (cost₀) ≤ m.dependency*A*Real.sqrt S := by
    have := m.dependency_pos
    have := F.pos
    cases i with
    | zero =>
      simp only [Method.cost,Finset.range_zero,Finset.sum_empty]
      positivity
    | succ i =>
      refine (m.cost_bound (stage).grid (zero_lt_one.trans_le hn) i (Nat.lt_of_succ_lt hi)).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.floor_le F.pos.le) m.dependency_pos.le)
        (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg _) (mul_pos m.dependency_pos F.pos).le
  have hR : 0 < R/3 + (cost₀) := by linarith only [hr',hc]
  have hP : 2*(R/3 + (cost₀))+2*m.padding (blend) (stageRoom).data.i (stage).grid i ≤ R := by
    linarith only [hp i le_rfl,hb,hL,hr']
  have hpad : 0 ≤ m.padding (blend) (stageRoom).data.i (stage).grid i := by
    unfold Method.padding
    exact le_trans (mul_nonneg (stageRoom).data.i.positive.le (blend).radius_nonneg) (le_max_left _ _)
  have he := (stageRoom).twin_match hi x hR (show _ ≤ R by linarith only [hP,hpad])
  let hU := (OffBall.rawInfo W (testing R x)).le
  filter_upwards [he,inputJet_twin (stageRoom) board.room hi (rad 0) X x hR hP,
    (stageRoom).match_rate (π₀) hi.le (testing R x),
    board.pack_near_zone h hτ hk (motionRows board X k) hi hw ht hF (hr.trans (by linarith only [hr'])) x,
    (Twin.first ν₀ hU).quasiMeasurePreserving.ae ((stageRoom).frozen_zero_on (π₀) hi.le hn)]
    with z hz hj hv hm' hs
  refine ⟨fun u h => (stageRoom).match_potential hz h,?_⟩
  intro h₃ h₄ u hf
  let V := (shapeMotion board hk X).perturb
  obtain ⟨_,hsafe,hn'⟩ := Board.sensor_jets W (blend) m B (stageRoom) hi.le
  have hgood := (stageRoom).frozenSafe_good (show z.1 ∈ (stageRoom).frozenSafe i by rw [hsafe];exact h₃)
  have he' := hs hgood (V.average volume z.1 - V.average volume z.2) x (R/3)
    (fun b hb y hy => hm' b hb y (hy.trans (by linarith only [hP,hpad]))) u hf
  rw [hn',map_sub,ContinuousLinearMap.sub_apply,sub_eq_zero] at he'
  have hu : (shapeMotion board hk X).response i z.1 u = (shapeMotion board hk X).response i z.2 u :=
    he'.trans (hv hz _ u hf)
  change (inputJet (stageRoom) (rad 0) X i z.1 + scanScale X • (shapeMotion board hk X).response i z.1) u =
    (inputJet (stageRoom) (rad 0) X i z.2 + scanScale X • (shapeMotion board hk X).response i z.2) u
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply,hj h₃ h₄ _ hf,hu]
end ShapeGauges
end Critical.Shield.Method.Vary
end


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeDriftParallelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
open ShapeGauges
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board (F₀.pinned rₛ) w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
variable {g H : ℝ} {X : TangentV}

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => F₀.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => F₀.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level (F₀.pinned rₛ) N θ k))
local notation "entryOrder" => Board.order (window) (raise)

local instance shapeDriftParallelSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeDriftParallelBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}

local notation "π₀" => coord (endLevel+1)
local notation "H₀" => UnitTorusL2
local notation "Dᵣ" => UnitTorusDomain
local notation "Z₀" => (ℕ → Ω)
local notation "ind" => level (F₀.pinned rₛ) N θ
local notation "R₀" => sensorRadius (F₀.pinned rₛ) l
open Shot.Thermal Shot Cubic.Warm
open scoped ComplexConjugate
variable {t : ℝ} {e r : ℕ}

local notation "d₀" => shapeSensor d.room d.fit d.small (upperValue d)
local notation "charge₀" => Tangent.Match.ShapeSolve.Sensor.rows (d₀)
local notation "s₀" => (F₀.pinned rₛ)
local notation "zone" => Room.safe (h₀) (ind k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local notation "ℓ₀" => level (F₀.pinned rₛ) N θ k
local notation "τ₀" => Real.sqrt (F₀.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(τ₀)
local notation "size₀" => A^3*(rad k)

def driftState (hk : k ≤ endIndex) (X : TangentV) (z : ℕ → Ω) (i : ℕ) :=
  -(scaling w A (r₀) X)⁻¹ • totalMotion d hk X i z

theorem drift_reach (hk : k ≤ endIndex) (X : TangentV)
    (hi : i < F₀.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe i →
      Room.Reach (s₀) i (d.driftState hk X z i) := by
  filter_upwards [totalMotion_reach d hk X hi] with z hz hs
  intro x y r f g hf hg he
  rw [driftState,ContinuousLinearMap.smul_apply,←Complex.coe_smul,inner_smul_left,hz hs hf hg he,mul_zero]

theorem drift_represent (hk : k ≤ endIndex) (hi : i ≤ endIndex) (x : PT) (z : ℕ → Ω) :
    Reading.report (d.site hk).positive (Move.current d hk hi X z) x =
    ((-(σ₀):ℝ):ℂ) * Reading.report (d.site hk).positive (Shot.sandwich (d.site hk) z (v₀).2.1
      (d.driftState hi X z (ℓ₀))) x := by
  let c := scaling w A (r₀) X
  have hc : c ≠ 0 := (Shot.factor_pos A (r₀) w.2.1.2.1 X).ne'
  have hv : (-c) • (v₀) = forward (r₀) w.2.1.2.1 X := by
    unfold passing
    rw [smul_smul,neg_mul_neg,mul_inv_cancel₀ hc,one_smul]
  have hu : (-c) • (d.driftState hi X z (ℓ₀)) = totalMotion d hi X (ℓ₀) z := by
    change (-c) • ((-c⁻¹) • totalMotion d hi X (ℓ₀) z) = _
    rw [smul_smul,neg_mul_neg,mul_inv_cancel₀ hc,one_smul]
  rw [Move.current_eq d hk hi,← hv]
  change Reading.report (d.site hk).positive (Shot.sandwich (d.site hk) z
    ((-c) • (v₀)).2.1 (totalMotion d hi X (ℓ₀) z)) x = _
  rw [← hu]
  exact report_scale (d.site hk) z (-c) (v₀).2.1 (d.driftState hi X z (ℓ₀)) x.1 x.2

theorem drift_amplitude (hk : k ≤ endIndex) (hi : i < (F₀.pinned rₛ).grid.k) (ha : 1 ≤ A)
    (hc : 0 ≤ c) (h : Move.Full d X 256 (σ₀) c) :
    ∃ U : (ℕ → Ω) → ℝ, Bound ν₀ 256 U (Real.exp ((c+3)*A)) ∧ ∀ᵐ z ∂ν₀,
      1+‖kinetic (v₀).2.1‖+‖d.driftState hk X z i‖ ≤ ‖U z‖ := by
  have hs : 0 < (σ₀) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hv : ‖kinetic (v₀).2.1‖ ≤ Real.exp (c*A) := by
    apply le_of_mul_le_mul_left _ hs
    rw [slope_matrix,mul_comm (σ₀)]
    let V := forward (r₀) w.2.1.2.1 X
    exact (norm_snd_le V.2.1.2).trans
      ((norm_snd_le V.2.1).trans ((norm_fst_le V.2).trans ((norm_snd_le V).trans h.1)))
  obtain ⟨Y,hY,hy⟩ := (h.2.1 i hi.le).add (h.2.2 hk i hi.le) (by decide)
  have he : 1 ≤ Real.exp (c*A) := Real.one_le_exp_iff.mpr (mul_nonneg hc (F₀.pinned rₛ).pos.le)
  have h₁ : Bound ν₀ 256 (fun _ => 1+‖kinetic (v₀).2.1‖) (2*Real.exp (c*A)) :=
    Bound.constant (by rw [Real.norm_of_nonneg (by positivity)]; linarith only [hv,he])
  have h₂ : Bound ν₀ 256 (fun z => (σ₀)⁻¹ • Y z) (2*Real.exp (c*A)) := by
    refine (hY.scale (σ₀)⁻¹).mono ?_
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hs.le),inv_mul_le_iff₀ hs]
    exact le_of_eq (by ring)
  refine ⟨_,(h₁.add h₂ (by decide)).mono ?_,?_⟩
  · rw [show (c+3)*A = 3*A+c*A by ring,Real.exp_add]
    linarith only [mul_le_mul_of_nonneg_right
      (show 4 ≤ Real.exp (3*A) by linarith only [ha,Real.add_one_le_exp (3*A)])
      (Real.exp_pos (c*A)).le]
  filter_upwards [hy] with z hz
  refine le_trans (add_le_add le_rfl ?_) (le_abs_self _)
  rw [smul_eq_mul,le_inv_mul_iff₀ hs]
  rw [driftState,← Complex.coe_smul,_root_.norm_smul,Complex.norm_real,norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
    ←mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]
  exact hz

local notation "φ₀" => TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val rₛ) (Subtype.property rₛ)
theorem drift_shifted (g : Regime C N θ) (hθ : 0 < θ) (hk : k ≤ endIndex)
    (X : TangentV) (hw : w ∈ Plate β J A) (ht : A^11*(τ₀) ≤ ρ)
    (hA : 32770 ≤ A) (ha : m.dependency ≤ A)
    (hz : Cubic.Warm.zone N (nearThreshold m (φ₀) M) θ (F₀.grid.t (ℓ₀+1)) ≤ ρ/4)
    {x y : UnitTorus} (hy : dist y x ≤ ρ/4) :
    let T (z : ℕ → Ω) := d.driftState hk X z (ℓ₀)
    ∀ᵐ z ∂twins W (testing ρ x),
      (∀ v : H₀, Alarm.Inside v y (5*(window₀)) →
        (s₀).potentialAt (ℓ₀) w z.1 v = (s₀).potentialAt (ℓ₀) w z.2 v) ∧
      (z.1 ∈ (h₀).safe (ℓ₀) → z.2 ∈ (h₀).safe (ℓ₀) →
        ∀ a : UnitTorus, ∀ u v : Dᵣ, Screen.Supported u (testing (window₀) a) →
          Screen.Supported v (testing (window₀) y) →
          ⟪(u:H₀),T z.1 (v:H₀)⟫_ℂ = ⟪(u:H₀),T z.2 (v:H₀)⟫_ℂ) := by
  intro T
  obtain ⟨hi,hp,_⟩ := d.scheduled_radius g hk
  have ha' : 1 ≤ A := by linarith only [hA]
  have h₀' : 60*A^4 ≤ A^11 := by
    refine le_trans (b:=A*A^4) (mul_le_mul_of_nonneg_right (by linarith only [hA]) (by positivity)) ?_
    rw [←pow_succ']
    exact pow_le_pow_right₀ ha' (by decide)
  have hc : 5*(window₀)+dist y x ≤ ρ/3 := by
    linarith only [ht,hy,mul_le_mul_of_nonneg_right h₀' (Real.sqrt_nonneg (F₀.grid.t (ℓ₀+1)))]
  have hw' : 20*m.dependency*A*(τ₀) ≤ ρ := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) ht
    have hu : 20*m.dependency*A ≤ 20*A^2 := by
      linarith only [mul_le_mul_of_nonneg_right ha F₀.pos.le]
    exact hu.trans ((mul_le_mul (by norm_num : (20:ℝ) ≤ 60)
      (pow_le_pow_right₀ ha' (by decide : 2 ≤ 4)) (sq_nonneg A) (by norm_num)).trans h₀')
  have hs : F₀.grid.t (ℓ₀) ≤ F₀.grid.t (ℓ₀+1) := (F₀.grid.step _ hi).1
  filter_upwards [totalMotion_twin_third d g hθ hk X hw hi hp hs le_rfl hz hw' x] with z h
  have h' {u : H₀} (hu : Alarm.Inside u y (5*(window₀))) : Alarm.Inside u x (ρ/3) := by
    filter_upwards [hu] with p hf hn
    exact hf fun hp => hn (((dist_triangle p y x).trans (add_le_add hp le_rfl)).trans hc)
  refine ⟨fun _ h₁ => h.1 _ (h' h₁),?_⟩
  intro h₁ h₂ _ u v _ h₄
  have h₅ : Alarm.Inside (v:H₀) y (5*(window₀)) :=
    (show Alarm.Inside (v:H₀) y (window₀) from h₄).mono
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  unfold T driftState
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,h.2 h₁ h₂ _ (h' h₅)]

theorem drift_sample_twins (g : Regime C N θ) (hθ : 0 < θ)
    (hk : k ≤ endIndex) (hw : w ∈ Plate β J A)
    (ht : A^11*(τ₀) ≤ ρ) (hA : 32770 ≤ A) (ha : m.dependency ≤ A)
    (hz : Cubic.Warm.zone N (nearThreshold m (φ₀) M) θ (F₀.grid.t (ℓ₀+1)) ≤ ρ/4)
    {E L : ℝ} (hh : SlotSize (d.site hk) (size₀) L E) (x : PT) (u : UnitTorus) (hu : dist x.2 u ≤ ρ/4) :
    let T (z : ℕ → Ω) := d.driftState hk X z (ℓ₀)
    let Y := d.shapeSample hk X x
    ∀ᵐ z ∂twins W (testing ρ u), z.1 ∈ (h₀).safe (ℓ₀) → z.2 ∈ (h₀).safe (ℓ₀) →
      ‖Y z.1 - Y z.2‖ ≤ (σ₀) * (4096*L^11*Real.sqrt E *
        ((1+‖kinetic (v₀).2.1‖)+(‖T z.1‖+‖T z.2‖))) := by
  intro T Y
  let U := testing ρ u
  obtain ⟨hi,hp,hq⟩ := d.scheduled_radius g hk
  have hn := (Twin.second ν₀ (OffBall.rawInfo W U).le).quasiMeasurePreserving.ae
    (d.drift_reach hk X hi)
  have hn' := d.drift_represent (X:=X) hk hk x
  have h₁ : 1 ≤ A := by linarith only [hA]
  have hv := d.fit.pos hk
  have h₂ : (τ₀) ≤ 2*(size₀) := hq.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left hv.le (one_le_pow₀ h₁)) (by norm_num))
  have h₃ : 32770*(size₀) ≤ (window₀) := by
    rw [←mul_assoc]
    exact mul_le_mul ((mul_le_mul_of_nonneg_right hA
      (by positivity : 0 ≤ A^3)).trans_eq (by ring)) hp hv.le (by positivity)
  have h₄ : (size₀) ≤ (window₀) := mul_le_mul
    (pow_le_pow_right₀ h₁ (by decide)) hp hv.le (by positivity)
  have h₅ : 0 ≤ (window₀) := by positivity
  filter_upwards [d.drift_shifted g hθ hk X hw ht hA ha hz hu,hn] with z hz' hT hx hy
  have hσ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  change ‖Reading.report (d.site hk).positive (Move.current d hk hk X z.1) x -
    Reading.report (d.site hk).positive (Move.current d hk hk X z.2) x‖ ≤ _
  rw [hn',hn',←mul_sub,norm_mul,Complex.norm_real,norm_neg,
    Real.norm_of_nonneg (show 0 ≤ (σ₀) from hσ.le)]
  refine mul_le_mul_of_nonneg_left (hh.report_compare (v₀).2.1 (T z.2) (T z.1) ?_ ?_ ?_) hσ.le
  · intro hx u h
    apply (show (F₀.pinned rₛ).potentialAt (ℓ₀) w z.1 (u:H₀) = (F₀.pinned rₛ).potentialAt (ℓ₀) w z.2 (u:H₀) →
        (d.site hk).b.V z.1 (u:H₀) = (d.site hk).b.V z.2 (u:H₀) by
      rw [(h₀).potential,(h₀).potential]; exact fun h => h)
    apply hz'.1
    rcases h with h|h
    · filter_upwards [h] with p hp
      intro he
      apply hp
      intro hy
      apply he
      exact (dist_triangle p x.1 x.2).trans
        ((add_le_add (show dist p x.1 ≤ (size₀) from hy) hx).trans
          (by linarith only [h₃,h₅]))
    exact h.mono (by linarith only [h₄,h₅])
  · intro u v hf' hg'
    exact hz'.2 hx hy _ u v (hf'.mono h₄) (hg'.mono h₄)
  · intro hxy u v hf' hg'
    rw [←inner_conj_symm]
    have he : (size₀) + (τ₀) + (size₀) < dist x.2 x.1 := by
      rw [dist_comm]
      linarith only [hxy,h₂,hh.pos]
    rw [hT hy hg' hf' he,map_zero]
theorem drift_proxy_price (g : Regime C N θ) (hθ : 0 < θ)
    (hk : k ≤ endIndex) (hw : w ∈ Plate β J A)
    (ht : A^11*(τ₀) ≤ ρ) (hA : 32770 ≤ A) (ha : m.dependency ≤ A)
    (hz : Cubic.Warm.zone N (nearThreshold m (φ₀) M) θ (F₀.grid.t (ℓ₀+1)) ≤ ρ/4)
    {E L : ℝ} (hh : SlotSize (d.site hk) (size₀) L E) (hc : 0 ≤ c)
    (h₁ : Move.Full d X 256 (σ₀) c)
    (h₂ : 2*(4096*L^11*Real.sqrt E)*Real.exp ((c+3)*A) ≤ Real.exp (-40*A)) :
    d.driftProximity hk X ρ (Real.exp (-40*A)) := by
  intro t x hx
  let R := 4096*L^11*Real.sqrt E
  let U := (OffBall.rawInfo W (Metric.closedBall x ρ)).le
  have h₄ := Twin.first ν₀ U
  have h₅ := Twin.second ν₀ U
  have hi := (d.scheduled_radius g hk).1
  obtain ⟨V,hV,hv⟩ := d.drift_amplitude hk hi (by linarith only [hA]) hc h₁
  have hR : 0 ≤ R := by have := hh.large; unfold R; positivity
  have hσ : 0 < (σ₀) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hb := (((hV.lift _ h₄).norm.add (hV.lift _ h₅).norm (by decide)).limit
    (by decide : 128 ≤ 256)).scale R
  rw [Real.norm_of_nonneg hR] at hb
  refine ⟨_,hb.mono ((le_of_eq ?_).trans h₂),?_⟩
  · unfold R; ring
  filter_upwards [d.drift_sample_twins (X:=X) g hθ hk hw ht hA ha hz hh t x hx,
    h₄.quasiMeasurePreserving.ae hv,h₅.quasiMeasurePreserving.ae hv] with z hz hu ho hp hq
  change _ ≤ (σ₀)*‖R*(‖V z.1‖+‖V z.2‖)‖
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R*(‖V z.1‖+‖V z.2‖))]
  refine (hz hp hq).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hR) hσ.le)
  refine le_trans ?_ (add_le_add hu ho)
  linarith only [norm_nonneg (kinetic (v₀).2.1)]

local notation "sizeₐ" => A^2/32769*(rad k)
private theorem drift_aperture_cost {γ : ℝ} (hg : 0 < γ) (c u : ℝ) :
    ∀ᶠ A in atTop,
      4096*(Real.exp A^21)^11*Real.sqrt (Real.exp (-(γ*A^2)))*Real.exp ((c+3)*A) ≤
        Real.exp (-u*A) := by
  filter_upwards [eventually_ge_atTop (4096:ℝ),eventually_ge_atTop (2*(c+u+300)/γ)] with A ha h
  have hp : 4096 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
  have hA : 0 ≤ A := by linarith only [ha]
  have ht : 2*(c+u+300)*A ≤ γ*A^2 := by
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hg).mp h) hA]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (Real.exp A^21)^11))
    (Real.sqrt_nonneg _)) (Real.exp_pos _).le).trans ?_
  rw [←pow_mul,←Real.exp_nat_mul,←Real.exp_add,
    Real.sqrt_eq_rpow,←Real.exp_mul,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  norm_num
  linarith only [ht,hA]

theorem drift_aperture_distant (g : Regime C N θ)
    (hk : k ≤ endIndex) (p : PT)
    (hfar : A^2*rad k < dist p.1 p.2)
    (hA : 32769 ≤ A) (hc : 0 ≤ c)
    (h₁ : Move.Full d X 256 (σ₀) c)
    {E L : ℝ} (hh : SlotSize (d.site hk) (sizeₐ) L E) {q₁ : ℝ}
    (h₂ : 4096*L^11*Real.sqrt E*Real.exp ((c+3)*A) ≤ q₁) :
    ∃ Z : (ℕ → Ω) → ℝ, Bound ν₀ 128 Z q₁ ∧
      ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (ℓ₀) →
        ‖Reading.report (d.site hk).positive (Move.current d hk hk X z) p‖ ≤ (σ₀)*‖Z z‖ := by
  let R := 4096*L^11*Real.sqrt E
  obtain ⟨hi,_,hsize⟩ := d.scheduled_radius g hk
  obtain ⟨V,hV,hv⟩ := d.drift_amplitude hk hi (by linarith only [hA]) hc h₁
  have hR : 0 ≤ R := by have := hh.large; unfold R; positivity
  have hb := ((hV.norm).limit (by decide : 128 ≤ 256)).scale R
  rw [Real.norm_of_nonneg hR] at hb
  refine ⟨_,hb.mono h₂,?_⟩
  have hs₀ : (rad k) ≤ (sizeₐ) := le_mul_of_one_le_left (d.fit.pos hk).le
    ((one_le_div (by norm_num : (0:ℝ)<32769)).mpr
      (hA.trans (le_self_pow₀ (by linarith only [hA]) (by decide))))
  have hdist : 32769*(sizeₐ) < dist p.1 p.2 := by
    rw [show 32769*(sizeₐ) = A^2*rad k by ring];exact hfar
  have hσ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  filter_upwards [d.drift_reach hk X hi,hv] with z hT hZ hz
  change ‖Reading.report (d.site hk).positive (Move.current d hk hk X z) p‖ ≤ (σ₀)*‖R*‖V z‖‖
  rw [d.drift_represent,norm_mul,Complex.norm_real,norm_neg,
    Real.norm_of_nonneg (show 0 ≤ (σ₀) from hσ.le),
    Real.norm_of_nonneg (mul_nonneg hR (norm_nonneg _))]
  refine mul_le_mul_of_nonneg_left ((hh.report_west (v₀).2.1 (d.driftState hk X z (ℓ₀))
    zero_lt_one hdist ?_).trans (mul_le_mul_of_nonneg_left hZ hR)) hσ.le
  intro u v hu hv
  rw [←inner_conj_symm]
  have he : (sizeₐ)+(τ₀)+(sizeₐ) < dist p.2 p.1 := by
    change (τ₀) ≤ 2*rad k at hsize
    rw [dist_comm];linarith only [hsize,hs₀,hdist,hh.pos]
  rw [hT hz hv hu he,map_zero]



theorem drift_slots (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B M : ℝ)
    {θ : ℝ} (hθ : 0 < θ) (ht : θ ≤ 1) :
    ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {r : Set.Icc (0:ℝ) 1}
      {w : Input} {J C : ℝ} (d : Board (F.pinned r) w A θ M),
      w ∈ Plate β J A → Regime C A θ → d.DriftReserve →
      ∀ {k : ℕ} (hk : k ≤ Tangent.Radii.count A A θ) (X : TangentV),
        (∀ ρ, A^11*Real.sqrt (F.grid.t (level (F.pinned r) A θ k+1)) ≤ ρ →
          d.driftProximity hk X ρ (Real.exp (-40*A))) ∧
        ∀ p : PT, A^2*Tangent.Radii.radius A A θ k < dist p.1 p.2 →
        ∃ Z : (ℕ → Ω) → ℝ, Bound ν₀ 128 Z (Real.exp (-17*A)) ∧ ∀ᵐ z ∂ν₀,
          z ∈ d.room.self_of_nhds.safe (level (F.pinned r) A θ k) →
          ‖Reading.report (d.site hk).positive (Move.current d hk hk X z) p‖ ≤
            scaling w A (Tangent.Radii.radius A A θ 0) X * ‖Z z‖ := by
  obtain ⟨γ,hγ,hy⟩ := Room.scheduled_slot q Ω
  obtain ⟨δ,hδ,hy'⟩ := Room.scheduled_aperture q Ω
  let c := historyExponent m+61
  have hc : 61 ≤ c := le_add_of_nonneg_left (historyExponent_nonneg m)
  have hc' : 0 ≤ c := by linarith only [hc]
  let L := nearThreshold m (TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) M
  have hL : 0 ≤ L := (nearThreshold_pos _ _ _).le
  have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(3:ℕ):ℝ) (1/100) (by norm_num)
  have hlim' := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2:ℕ):ℝ) (1/100) (by norm_num)
  filter_upwards [hy,hy',proxy_decay hc hγ,drift_aperture_cost hδ c 17,
    shape_switch_ready W φ ψ m B,hlim.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/(9*256))),
    hlim'.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/(9*256))),
    eventually_ge_atTop (32770:ℝ),eventually_ge_atTop m.dependency,eventually_ge_atTop (8*L)]
    with A hg hg' he he' hs hl hl' hA ha hl₀ F r w J C d hw g hf k hk X
  let a := F.pinned r
  let R := Tangent.Radii.radius A A θ k
  let p := a.scheduled d.fit d.small hk
  let σ := scaling w A (Tangent.Radii.radius A A θ 0) X
  have hσ : 0 < σ := Shot.factor_pos _ _ _ _
  have h₀' := F.pos
  have h₁ : 1 ≤ A := by linarith only [hA]
  have hₛ : Real.exp ((historyExponent m+39)*A)*σ ≤ Real.exp (c*A)*σ :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (by unfold c; linarith only [F.pos])) hσ.le
  have hfull : Move.Full d X 256 σ c := by
    have h := hf.full X
    exact ⟨h.1.trans hₛ,fun i hi => (h.2.1 i hi).mono hₛ,
      fun {_} hk i hi => (h.2.2 hk i hi).mono hₛ⟩
  have hh : Real.log R ≤ -(1/100)*A := by linarith only [show Real.log R ≤ -A/100 from d.radius_upper hk]
  have hp := Real.exp_le_exp.mpr hh
  constructor
  · intro ρ hρ
    refine d.drift_proxy_price g hθ hk hw hρ hA ha ?_ ?_ hc' hfull he
    · let t := Real.sqrt (F.grid.t (level a A θ k+1))
      have hb : A^(θ/2)+Real.log A ≤ 2*A := by
        have h₁' : A^(θ/2) ≤ A := (Real.rpow_le_rpow_of_exponent_le h₁
          (by linarith only [ht] : θ/2 ≤ 1)).trans_eq (Real.rpow_one _)
        linarith only [h₁',Real.log_le_sub_one_of_pos F.pos]
      change L*(A^(θ/2)+Real.log A)*t ≤ ρ/4
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
      refine le_trans ?_ hρ
      rw [mul_right_comm _ t]
      exact mul_le_mul_of_nonneg_right (((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb hL) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
          (by ring : L*(2*A)*4 = 8*L*A)).trans
            ((mul_le_mul_of_nonneg_right hl₀ F.pos.le).trans (by
              rw [← sq]; exact pow_le_pow_right₀ h₁ (by decide)))) (Real.sqrt_nonneg _)
    · have hsmall : 9*(256*(A^3*Real.exp (Real.log R))) ≤ 1 := by
        rw [Real.rpow_natCast] at hl
        linarith only [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ A^3),hl]
      have h := hg d.room.self_of_nhds p.bound p.arc (hs F r) hsmall
      rw [Real.exp_log (d.fit.pos hk)] at h
      exact h
  intro t hfar
  refine d.drift_aperture_distant (X:=X) g hk t hfar (by linarith only [hA]) hc' hfull ?_ he'
  have hsmall : 9*(256*(A^2/32769*Real.exp (Real.log R))) ≤ 1 := by
    rw [Real.rpow_natCast] at hl'
    linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg A),hl']
  have h := hg' d.room.self_of_nhds p.bound p.arc (hs F r) hsmall
  rw [Real.exp_log (d.fit.pos hk)] at h
  exact h

end Board
end Gauge
end Critical.Shield.Method.Vary
end
