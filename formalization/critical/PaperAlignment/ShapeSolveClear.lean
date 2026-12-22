import PaperAlignment.ShapeSolveTwins
import PaperAlignment.ShapeMovedFull
import Critical.SpatialRestartRelayDiff
import Critical.TangentSlotNearClear
import PaperAlignment.ShapeSolveSolo
import Critical.TangentSlotNearEarlyApply

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveClearOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance solveClearSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solveClearBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Shot.Thermal Shot.Backheat
open scoped Classical
theorem short_twin (h : Regime C N τ)
    (hτ : 0 < τ) (hk : k ≤ endIndex) (X : Bloc) (hw : w ∈ Plate β J A)
    (hi : i < F.grid.k) {S F' : ℝ} (ht : rad k ≤ Real.sqrt S)
    (hF : nearThreshold m (blend) M ≤ F') (hr : Cubic.Warm.zone N F' τ S ≤ R)
    (x : UnitTorus) (hR : 0 < R/5 + (cost₀))
    (hP : 2*(R/5 + (cost₀))+2*m.padding (blend) (stageRoom).data.i (stage).grid i ≤ R) :
    ∀ᵐ z ∂twins W (testing R x),
      (∀ u : H₀, Inside u x (R/5) → (stage).potentialAt i w z.1 u = (stage).potentialAt i w z.2 u) ∧
      (z.1 ∈ (stageRoom).safe i → z.2 ∈ (stageRoom).safe i →
        ∀ u : H₀, Inside u x (R/5) → totalMotion board hk X i z.1 u = totalMotion board hk X i z.2 u) := by
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (by linarith only [(stage).large] : 1 ≤ A)
  have hpad : 0 ≤ m.padding (blend) (stageRoom).data.i (stage).grid i := by
    unfold Method.padding
    exact le_trans (mul_nonneg (stageRoom).data.i.positive.le (blend).radius_nonneg) (le_max_left _ _)
  have he := (stageRoom).twin_match hi x hR (show _ ≤ R by linarith only [hP,hpad])
  let hU := (OffBall.rawInfo W (testing R x)).le
  filter_upwards [he,inputJet_twin (stageRoom) board.room hi (rad 0) X x hR hP,
    (stageRoom).match_rate (π₀) hi.le (testing R x),
    board.pack_near_zone h hτ hk (motionRows board X k) hi hw ht hF hr x,
    (Twin.first ν₀ hU).quasiMeasurePreserving.ae ((stageRoom).frozen_zero_on (π₀) hi.le hn)]
    with z hz hj hv hm' hs
  refine ⟨fun u h => (stageRoom).match_potential hz h,?_⟩
  intro h₃ h₄ u hf
  let V := (shapeMotion board hk X).perturb
  obtain ⟨_,hsafe,hn'⟩ := Board.sensor_jets W (blend) m B (stageRoom) hi.le
  have hgood := (stageRoom).frozenSafe_good (show z.1 ∈ (stageRoom).frozenSafe i by rw [hsafe];exact h₃)
  have he' := hs hgood (V.average volume z.1 - V.average volume z.2) x (R/5)
    (fun b hb y hy => hm' b hb y (hy.trans (by linarith only [hP,hpad]))) u hf
  rw [hn',map_sub,ContinuousLinearMap.sub_apply,sub_eq_zero] at he'
  have hu : (shapeMotion board hk X).response i z.1 u = (shapeMotion board hk X).response i z.2 u :=
    he'.trans (hv hz _ u hf)
  change (inputJet (stageRoom) (rad 0) X i z.1 + scanScale X • (shapeMotion board hk X).response i z.1) u =
    (inputJet (stageRoom) (rad 0) X i z.2 + scanScale X • (shapeMotion board hk X).response i z.2) u
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply,hj h₃ h₄ _ hf,hu]

theorem near_start (h : Regime C N τ)
    (hτ : 0 < τ) (hk : k ≤ endIndex) (X : Bloc) (hw : w ∈ Plate β J A)
    (hl : l < (stage).grid.k) {S F' : ℝ} (ht : rad k ≤ Real.sqrt S) (hs : (stage).grid.t l ≤ S)
    (hF : nearThreshold m (blend) M ≤ F') (hr : Cubic.Warm.zone N F' τ S ≤ R)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*(blend).radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    (x : UnitTorus) :
    ∃ i ≤ l, (stage).grid.t l ≤ A^20*(stage).grid.t i ∧
      ((l:ℝ)-i)*Real.log (1+q.setup.g) ≤ 20*Real.log A ∧
      ∀ᵐ z ∂twins W (testing R x),
        (∀ u : H₀, Inside u x (R/5) → (stage).potentialAt i w z.1 u = (stage).potentialAt i w z.2 u) ∧
        (z.1 ∈ (stageRoom).safe i → z.2 ∈ (stageRoom).safe i →
          ∀ u : H₀, Inside u x (R/5) →
            totalMotion board hk X i z.1 u = totalMotion board hk X i z.2 u) := by
  obtain ⟨hl',hr',hp⟩ := board.near_base hw hτ hl
    ((board.fit.site_le h (Nat.zero_le k) hk).trans ht) hs hF hr
  obtain ⟨i,hi,hu,hh,hlog⟩ := cut_grid (stage) hl ((Real.sqrt_le_sqrt hs).trans hl')
  refine ⟨i,hi,hh,hlog,?_⟩
  have he := hi.trans_lt hl
  rcases hu with rfl|hu
  · refine short_twin board h hτ hk X hw he ht hF hr x ?_ ?_
    · simp only [Method.cost,Finset.range_zero,Finset.sum_empty,add_zero]
      positivity
    · simp only [Method.cost,Finset.range_zero,Finset.sum_empty,add_zero]
      linarith only [hp 0 hi,hr']
  obtain ⟨h₁,_,h₂⟩ := board.long_interior hw he hB hφ hm ha hu
  exact short_twin board h hτ hk X hw he ht hF hr x h₁ h₂

local notation "D₀" => Directions (endLevel+1)
local notation "rₓ" => Tangent.Radii.radius N A τ 0
local notation "ρ₀" => Critical.TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)
theorem short_quiet (hd : DecisionJets W (ρ₀) m B) (hs : board.DecisionSignals)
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

theorem near_finish
    (h : Regime C N τ) (hτ : 0 < τ) (hk : k ≤ endIndex) (X : Bloc) (hw : w ∈ Plate β J A)
    (hl : l < (stage).grid.k) {S F' : ℝ} (ht : rad k ≤ Real.sqrt S) (hs : (stage).grid.t l ≤ S)
    (hF : nearThreshold m (blend) M ≤ F') (hr : Cubic.Warm.zone N F' τ S ≤ R)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*(blend).radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    (x : UnitTorus) :
    ∃ i ≤ l, (stage).grid.t l ≤ A^20*(stage).grid.t i ∧
      ((l:ℝ)-i)*Real.log (1+q.setup.g) ≤ 20*Real.log A ∧
      ∀ᵐ z ∂twins W (testing R x),
        z.1 ∈ (stageRoom).safe l → z.2 ∈ (stageRoom).safe l →
        Rest (stageRoom) i l x (R/5) z.1 → Rest (stageRoom) i l x (R/5) z.2 →
        ∀ u : UnitTorusDomain, Screen.Supported u (testing (R/5) x) →
          (stage).potentialAt l w z.1 (u:H₀) = (stage).potentialAt l w z.2 (u:H₀) ∧
          totalMotion board hk X l z.1 (u:H₀) = totalMotion board hk X l z.2 (u:H₀) := by
  obtain ⟨i,hi,hu,hv,htw⟩ := near_start board h hτ hk X hw hl ht hs hF hr hB hφ hm ha x
  refine ⟨i,hi,hu,hv,?_⟩
  let hU := (OffBall.rawInfo W (testing R x)).le
  have he := short_quiet board (sensor_jets W (blend) m B) board.sensor_signals hi hl.le hk X x (R/5)
  have hc : (stageRoom).safe l ⊆ (stageRoom).safe i := Shot.later_safe (stageRoom) hi
  filter_upwards [htw,(Twin.first ν₀ hU).quasiMeasurePreserving.ae he,
    (Twin.second ν₀ hU).quasiMeasurePreserving.ae he] with z hz h₁ h₂
  intro hv₁ hv₂ hr₁ hr₂ u hu
  obtain ⟨he₁,he₂⟩ := h₁ hv₁ hr₁ u hu
  obtain ⟨he₃,he₄⟩ := h₂ hv₂ hr₂ u hu
  have hq := hz.2 (hc hv₁) (hc hv₂) (u:H₀) hu
  exact ⟨he₁.trans ((hz.1 (u:H₀) hu).trans he₃.symm),he₂.trans (hq.trans he₄.symm)⟩
theorem near_clear
    (h : Regime C N τ) (hτ : 0 < τ) (hk : k ≤ j) (X : Bloc) (hw : w ∈ Plate β J A)
    (hj : j < endIndex) (hj' : indices j ≤ l) (hl : l < (stage).grid.k)
    {t F' : ℝ} (ht : rtime j ≤ t) (hs : t ∈ (stage).grid.arc l)
    (hF : nearThreshold m (blend) M ≤ F') (hr : Cubic.Warm.zone N F' τ (radiusTime t) ≤ R)
    (hu : R ≤ A^3*Real.exp t)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*(blend).radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    (x : UnitTorus) :
    ∀ᵐ z ∂twins W (testing R x),
      z.1 ∈ (stageRoom).safe l → z.2 ∈ (stageRoom).safe l →
      Rest (stageRoom) (nearFace (stage) N τ j) l x (A^3*Real.exp t) z.1 →
      Rest (stageRoom) (nearFace (stage) N τ j) l x (A^3*Real.exp t) z.2 →
      ∀ u : UnitTorusDomain, Screen.Supported u (testing (R/5) x) →
        (stage).potentialAt l w z.1 (u:H₀) = (stage).potentialAt l w z.2 (u:H₀) ∧
        totalMotion board (hk.trans hj.le) X l z.1 (u:H₀) =
          totalMotion board (hk.trans hj.le) X l z.2 (u:H₀) := by
  have hw₁ : rad k ≤ Real.sqrt (radiusTime t) := by
    rw [radiusTime,Real.sqrt_sq (Real.exp_pos _).le]
    exact (board.fit.site_le h hk hj.le).trans
      ((Real.log_le_iff_le_exp (board.fit.pos hj.le)).mp ht)
  have hc := ((stage).grid.onArc hl.le hs).before
  change (stage).grid.t l ≤ RealAxis.HeatSymbol.time (-t) at hc
  rw [RealAxis.HeatSymbol.time,neg_neg] at hc
  obtain ⟨i,hi,hu',_,hh⟩ := near_finish board h hτ (hk.trans hj.le) X hw hl
    hw₁ hc hF hr hB hφ hm ha x
  have hv := board.nearFace_first hj hj' hl hi hu'
  have hu₁ : R/5 ≤ A^3*Real.exp t := by
    have := (stage).pos
    linarith only [hu,show 0 ≤ A^3*Real.exp t by positivity]
  filter_upwards [hh] with z hz
  intro h₁ h₂ h₃ h₄
  exact hz h₁ h₂ (h₃.inside hv hu₁) (h₄.inside hv hu₁)

end ShapeGauges
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveEarlyApplyOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance solveEarlyApplySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solveEarlyApplyBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Shot.Thermal Shot.Backheat
open scoped Classical

open Shot
local notation "Z₀" => (ℕ → Ω)
theorem initial_entry (hk : k ≤ endIndex) (X : Bloc) (hl : l ≤ (stage).grid.k)
    {t : ℝ} (ht : t ∈ (stage).grid.arc l) (p : Ends) {z : Z₀} (hz : z ∈ (stageRoom).safe l) :
    let a := (stageRoom).contact hl ht
    kept board hk X hl ht p z =
      -slotOutput a z (forward (rad 0) w.2.1.2.1 X).2.1 (totalMotion board hk X l z)
        (markedSource a p.1) (markedSource a p.2) := by
  intro a
  rw [kept_eq,Set.indicator_of_mem hz]
  unfold shapeSlot
  rfl


theorem early_mix (hk : k ≤ endIndex) (X : Bloc)
    (hl : l < (stage).grid.k) {t : ℝ} (ht : t ∈ (stage).grid.arc l)
    (p : Ends) (Q : Set (ℕ → Ω)) (hQ : MeasurableSet Q) (hQ' : Q ⊆ (stageRoom).safe l)
    {r E L Y : ℝ} (hr : 0 < r) (hr' : 9*(256*r) ≤ 1) (hR : 32769*r < R/240)
    (ha : ((stageRoom).contact hl.le ht).S ≤ r^2) (hb : Real.sqrt ((stage).grid.t (l+1)) ≤ 2*r)
    (hL : 1 ≤ L) (he₀ : 0 ≤ E) (he₁ : E ≤ 1) (hH : 0 < H)
    (hv : H+‖kinetic (forward (rad 0) w.2.1.2.1 X).2.1‖ ≤ ((stageRoom).contact hl.le ht).S*Y)
    (hT : Capped ((ν₀).restrict ((stageRoom).safe l)) 128 (totalMotion board hk X l) Y)
    (hleg : ∀ z x, let a := (stageRoom).contact hl.le ht
      EarlyLeg a z (markedSource a x) x r L E)
    (he : dist p.1 p.2 ≤ R/240 → ∀ᵐ z ∂twins W (testing R p.1),
      z.1 ∈ Q → z.2 ∈ Q →
        let a := (stageRoom).contact hl.le ht
        (∀ x, dist p.1 x ≤ R/240 →
          ‖a.G z.1 (markedSource a x)-a.G z.2 (markedSource a x)‖ ≤ E/a.S) ∧
        ∀ v : UnitTorusDomain, Alarm.Inside (v:H₀) p.2 r →
          totalMotion board hk X l z.1 (v:H₀) = totalMotion board hk X l z.2 (v:H₀)) :
    let a := (stageRoom).contact hl.le ht
    let V := kept board hk X hl.le ht p
    let B₀ := earlyCost L E a.S*(2*Y)
    (2*R ≤ dist p.1 p.2 → Capped ((ν₀).restrict Q) 4 V B₀) ∧
    Capped ((twins W (testing R p.1)).restrict (Q ×ˢ Q)) 4 (fun z => V z.1 - V z.2)
      (2*B₀) := by
  intro a V B₀
  let v := (forward (rad 0) w.2.1.2.1 X).2.1
  let T := totalMotion board hk X l
  have hc : Capped ((ν₀).restrict Q) 128 T Y :=
    hT.mono_measure (Measure.restrict_mono hQ' le_rfl)
  have remote (hxy : R/240 ≤ dist p.1 p.2) : Capped ((ν₀).restrict Q) 128 V B₀ := by
    refine early_single hc (earlyCost_nn L E a.S) ?_
    filter_upwards [ae_restrict_mem hQ,ae_restrict_of_ae (totalMotion_reach board hk X hl)] with z hz ht'
    unfold V
    rw [initial_entry board hk X hl.le ht p (hQ' hz),norm_neg]
    refine (early_far v (T z) hH hr hr' ha hL he₀ he₁ (hleg z _) (hleg z _)
      (hR.trans_le hxy) ?_).trans (early_fee a.positive hL he₀ he₁ hv (norm_nonneg _))
    intro u u' hu hu'
    rw [←inner_conj_symm]
    have hm : ⟪T z (u':H₀),(u:H₀)⟫_ℂ = 0 := by
      exact ht' (hQ' hz) hu' hu (by rw [dist_comm];linarith only [hr,hR,hxy,hb])
    rw [hm,map_zero]
  have h₁ := Twin.first ν₀ (OffBall.rawInfo W (testing R p.1)).le
  have h₂ := Twin.second ν₀ (OffBall.rawInfo W (testing R p.1)).le
  have hR₀ : 0 ≤ R := by linarith only [hr,hR]
  refine ⟨fun hxy => cap_four hQ (remote (by linarith only [hR₀,hxy])),
    cap_four (hQ.prod hQ) ?_⟩
  rcases le_total (R/240) (dist p.1 p.2) with hf | hf
  · exact cap_on_twins h₁ h₂ hQ (remote hf)
  refine early_twins h₁ h₂ hQ hc (earlyCost_nn L E a.S) ?_
  filter_upwards [ae_restrict_of_ae (he hf),ae_restrict_mem (hQ.prod hQ)] with z hz ht'
  obtain ⟨hd,hD⟩ := hz ht'.1 ht'.2
  unfold V
  rw [initial_entry board hk X hl.le ht p (hQ' ht'.1),
    initial_entry board hk X hl.le ht p (hQ' ht'.2),neg_sub_neg,norm_sub_rev]
  refine (early_twin v (T z.1) (T z.2) hL he₀ (hleg z.2 _) (hleg z.1 _)
    (hd _ (by rw [dist_self]; positivity)) (hd _ hf) hD).trans ?_
  exact early_difference_fee a.positive hL he₀ he₁
    ((le_add_of_nonneg_left hH.le).trans hv) hT.pos (by positivity)


theorem early_apply (a : InitialLenses q)
    (hk : k ≤ endIndex) (X : Bloc) (hl : l < (stage).grid.k) {t : ℝ} (ht : t ∈ (stage).grid.arc l)
    (hsmall : Alarm.Thermal.Slender t) (p : Ends) (Q : Set (ℕ → Ω)) (hQ : MeasurableSet Q)
    (hQ' : Q ⊆ (stageRoom).safe l) (hr : 20000000*Real.exp t ≤ R) (hr' : R ≤ 1)
    (hc : a.C ≤ R/Real.exp t)
    (hb : (stage).grid.t (l+1) ≤ 2*(Real.exp t)^2) {L : ℝ} (hL : 1 ≤ L) (hL' : a.C ≤ L)
    (hH : 0 < H)
    (hV : ∀ z, ‖((stageRoom).stage l).V z‖ ≤ L/(Real.exp t)^2)
    (hv : H+‖kinetic (forward (rad 0) w.2.1.2.1 X).2.1‖ ≤ L*H)
    (hT : Capped ((ν₀).restrict ((stageRoom).safe l)) 128 (totalMotion board hk X l) (L*H/(Real.exp t)^2))
    (he : ∀ᵐ z ∂twins W (testing R p.1),
      z.1 ∈ Q → z.2 ∈ Q →
        ∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) p.1) →
          (stage).potentialAt l w z.1 (v:H₀) = (stage).potentialAt l w z.2 (v:H₀) ∧
          totalMotion board hk X l z.1 (v:H₀) = totalMotion board hk X l z.2 (v:H₀)) :
    let V := kept board hk X hl.le ht p
    let B₀ := earlyCost (12*L^2) (initialError a.γ R t) ((Real.exp t)^2) *
      (2*(L*H/(Real.exp t)^2))
    (2*R ≤ dist p.1 p.2 → Capped ((ν₀).restrict Q) 4 V B₀) ∧
    Capped ((twins W (testing R p.1)).restrict (Q ×ˢ Q)) 4 (fun z => V z.1 - V z.2)
      (2*B₀) := by
  let y := (stageRoom).contact hl.le ht
  have ht' : y.S = Real.exp t^2 := by
    change RealAxis.HeatSymbol.time (-t) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
  have hpos := Real.exp_pos t
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hr
  have hr₀ : 0 < initialRadius R := by unfold initialRadius;positivity
  have hr₁ : Real.exp t ≤ initialRadius R := by unfold initialRadius;linarith only [hr]
  have hs₀ : y.S ≤ (initialRadius R)^2 :=
    ht'.le.trans (pow_le_pow_left₀ hpos.le hr₁ _)
  have he₁ : Real.sqrt ((stage).grid.t (l+1)) ≤ 2*initialRadius R :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [hb,pow_le_pow_left₀ hpos.le hr₁ 2,sq_nonneg (initialRadius R)]⟩
  have h₁ : 1 ≤ 12*L^2 := by nlinarith only [hL]
  have h₂ : initialError a.γ R t ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg a.pos.le (by positivity)))
  have ht₀ := a.leg (stageRoom) hl.le ht hsmall hR hL hL' hc (by
    intro z
    change ‖((stageRoom).stage l).V (restore W z)‖ ≤ L/y.S
    rw [ht']
    exact hV (restore W z))
  have h₃ : H+‖kinetic (forward (rad 0) w.2.1.2.1 X).2.1‖ ≤ y.S*(L*H/Real.exp t^2) := by
    rwa [ht',mul_div_cancel₀ _ (by positivity)]
  have hw := early_mix board (R:=R) hk X hl ht p Q hQ hQ' hr₀ (by unfold initialRadius;linarith only [hr'])
    (by unfold initialRadius;linarith only [hR]) hs₀ he₁ h₁
    (by unfold initialError;positivity) h₂ hH h₃ hT ht₀.1
  have he' : dist p.1 p.2 ≤ R/240 → ∀ᵐ z ∂twins W (testing R p.1),
      z.1 ∈ Q → z.2 ∈ Q →
        (∀ x, dist p.1 x ≤ R/240 →
          ‖y.G z.1 (markedSource y x)-y.G z.2 (markedSource y x)‖ ≤ initialError a.γ R t/y.S) ∧
        ∀ v : UnitTorusDomain, Alarm.Inside (v:H₀) p.2 (initialRadius R) →
          totalMotion board hk X l z.1 (v:H₀) = totalMotion board hk X l z.2 (v:H₀) := by
    intro hxy
    filter_upwards [he] with z hz h₁' h₂'
    refine ⟨fun x hx => ht₀.2 hx (fun u hu => (hz h₁' h₂' u hu).1),?_⟩
    intro v hv'
    refine (hz h₁' h₂' v ?_).2
    filter_upwards [hv'] with u hu
    intro he''
    refine hu (fun hm => he'' ?_)
    apply Metric.mem_closedBall.mpr
    have hu' := Metric.mem_closedBall.mp hm
    rw [dist_comm p.1] at hxy
    unfold initialRadius at hu'
    exact (dist_triangle u p.2 p.1).trans (by linarith only [hu',hxy,hR])
  specialize hw he'
  dsimp only at hw
  change ((stageRoom).contact hl.le ht).S = _ at ht'
  rwa [ht'] at hw



end ShapeGauges
end Critical.Shield.Method.Vary
end
