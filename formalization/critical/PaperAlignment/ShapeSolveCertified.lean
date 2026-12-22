import PaperAlignment.ShapeSolveScalable

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveCertifiedOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

omit [StandardBorelSpace Ω] in
theorem shape_marked_schedule (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B c : ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ A in atTop,
      ∀ (F : ShapeGauges W φ ψ m B A) (r₀ : Shape) {N τ : ℝ},
        Fit N A τ → MarkedSchedule (F.pinned r₀) N c γ := by
  obtain ⟨γ,hγ,hy⟩ := Room.marked_panel q
  refine ⟨γ,hγ,?_⟩
  filter_upwards [shape_switch_ready W φ ψ m B,hy,marked_exception q.setup.loss.K,
    Cubic.Warm.marked_price hγ c,Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β)),
    eventually_ge_atTop (2*Real.pi/β)] with A hr hh hq hw hβ hπ F r₀ N τ f
  refine ⟨hr F r₀,hβ,?_,hq,
    fun hg => hw f.positive.le f.low hg⟩
  intro w h l hl
  refine hh h hl (hr F r₀) ?_
  have ht := (div_le_iff₀ q.beta).mp hπ
  have he : Real.sqrt (F.grid.t (l+1)) ≤ Real.exp (-(β*A)) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,(F.grid.last _ hl).trans_eq ?_⟩
    rw [sq,← Real.exp_add]
    ring_nf
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
  linarith only [ht,Real.add_one_le_exp (β*A)]

def totalMotion (hk : k ≤ endIndex) (X : Bloc) (l : ℕ) (z : ℕ → Ω) :=
  inputJet (stageRoom) (rad 0) X l z + fedValue board hk X l z

theorem totalMotion_eq (hk : k ≤ endIndex) (X : Bloc) (l : ℕ) (z : ℕ → Ω) :
    totalMotion board hk X l z =
      inputJet (stageRoom) (rad 0) X l z -
      (((-scanScale X : ℝ)):ℂ) • (shapeMotion board hk X).response l z := by
  have he (c : ℝ) (T : Op) : (c:ℂ) • T = c • T := by
    refine ContinuousLinearMap.ext fun f => ?_
    simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
  rw [he,neg_smul,sub_neg_eq_add]
  rfl

theorem totalMotion_aligned (hj : j < endIndex) (hr : Regime C N τ) (X : Bloc)
    {l : ℕ} (hℓ : l ∈ Set.Ico (indices j) (indices (j+1))) :
    ∀ᵐ z ∂ν₀, z ∈ (stageRoom).safe (l+1) →
      let h := (stageRoom)
      let T := totalMotion board (Board.lagged hj) X
      T (l+1) z - T l z = (stage).update l (h.maskRate l z (v₀ X) (T l z)) := by
  let d := shapeMotion board (Board.lagged hj) X
  have ha : 1 ≤ A := board.fit.positive.le.trans board.fit.low
  have hk : l+1 ≤ F.grid.k := (show l+1 ≤ indices (j+1) from hℓ.2).trans
    ((stage).scheduled board.fit board.small hj).bound
  have hu : Shot.Propagates (stageRoom) 0 d.response l (l+1) := by
    refine (stageRoom).propagates _ _ _ _ board.room hk ?_
    intro r hr'
    apply d.silent ha
    intro i _
    have hi := i.1.1.1.isLt.le
    exact Nat.lt_succ.mpr ((board.level_le hj.le (hi.trans (Nat.sub_le j 1)) hr).trans
      (hℓ.1.trans (Finset.mem_Ico.mp hr').1))
  have hv := (stageRoom).shape_follows hk hu (v₀ X)
    ((stageRoom).shapeJet φ ψ (v₀ X) X.1) (scanScale X)
  filter_upwards [(ae_restrict_iff' ((stageRoom).safe_meas hk)).mp hv] with z hz
  intro hs h T
  have he := hz hs l (Finset.mem_Ico.mpr ⟨le_rfl,Nat.lt_succ_self _⟩)
  exact sub_eq_of_eq_add' he

variable {board} {l : ℕ} {D γ : ℝ}

theorem ShapeScalable.charge (hc : ShapeScalable board X H D)
    (hi : k ≤ endIndex) (hl : l ≤ F.grid.k) :
    ∃ Y : (ℕ → Ω) → ℝ, Bound ν₀ 4 Y (2*(Real.exp (D*A)*H)) ∧ ∀ᵐ z ∂ν₀,
      z ∈ (stageRoom).safe l → ‖totalMotion board hi X l z‖ ≤ Y z := by
  obtain ⟨Y,hY,hy⟩ := (hc.2.1 l hl).capped.add (hc.2.2 hi l hl) (by decide)
  rw [two_mul]
  refine ⟨Y,hY.limit (by decide),?_⟩
  filter_upwards [hy] with z hz
  intro hs
  rw [Set.indicator_of_mem hs] at hz
  exact hz

theorem ShapeScalable.quiet_price (hc : ShapeScalable board X H D)
    (hj : j < endIndex) (hr : Regime C N τ)
    (hℓ : l ∈ Set.Ico (indices j) (indices (j+1))) (hl : l < F.grid.k)
    (hw : MarkedSchedule (stage) N D γ)
    (p : Ends) (E : Set (ℕ → Ω))
    (he : ∀ z ∉ E, z ∈ (stageRoom).safe (l+1) ∧ (stageRoom).Quiet (l+1) 0 p.1 z ∧
      (stageRoom).Quiet (l+1) 0 p.2 z) :
    let r := shapeMotion board (Board.lagged hj) X
    let a := -scanScale X
    let U := shapeAdjusted (stageRoom) (r.response l) a hl.le (F.grid.arc_right l) (rad 0) X
    let V := shapeAdjusted (stageRoom) (r.response (l+1)) a hl (F.grid.arc_left (l+1)) (rad 0) X
    Capped ν₀ 4 (Eᶜ.indicator ((V (Cubic.Warm.sample p)).tangent - (U (Cubic.Warm.sample p)).tangent))
      (markedAllowance A D γ*H) := by
  intro r a U V
  have hh := totalMotion_aligned board hj hr X hℓ
  obtain ⟨Y,hY,hy⟩ := hc.charge (Board.lagged hj) hl
  obtain ⟨Z,hZ,hz⟩ := hc.charge (Board.lagged hj) hl.le
  let L := Real.exp (D*A)*H
  let v := forward (rad 0) w.2.1.2.1 X
  have hk : ‖Trajectory.Body.kinetic (v₀ X).2.1‖ ≤ L :=
    (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans
      ((norm_fst_le v.2).trans ((norm_snd_le v).trans hc.1)))
  have hp' : 0 ≤ L := (norm_nonneg _).trans hk
  let G := fun z => L+(Y z+Z z)
  have hc' : Bound ν₀ 4 G (5*Real.exp (D*A)*H) :=
    ((Bound.constant (x:=L) (Real.norm_of_nonneg hp').le).add (hY.add hZ (by decide))
      (by decide)).mono (by unfold L; linarith)
  rw [markedAllowance,mul_assoc _ (5*Real.exp (D*A))]
  refine hc'.capped.weighted (by positivity) ?_
  filter_upwards [hh,hy,hz] with z h₁ h₂ h₃
  by_cases h : z ∈ E
  · rw [Set.indicator_of_not_mem (show z ∉ Eᶜ from fun h' => h' h),norm_zero]
    positivity
  obtain ⟨hs,hx,hv⟩ := he z h
  rw [Set.indicator_of_mem (Set.mem_compl h),Pi.sub_apply]
  have h₄ := h₁ hs
  have h₅ := h₂ hs
  have h₆ := h₃ (Shot.later_safe (stageRoom) (Nat.le_succ l) hs)
  dsimp only at h₄
  simp only [totalMotion_eq] at h₄ h₅ h₆
  refine ((hw.panel (stageRoom) hl).shape_jump
    (inputJet (stageRoom) (rad 0) X l) (inputJet (stageRoom) (rad 0) X (l+1))
    (r.response l) (r.response (l+1)) a (v₀ X) hw.ready hw.small p hx hv hs h₄).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (add_le_add hk (add_le_add h₅ h₆)).trans (le_abs_self (G z))

end ShapeGauges
end Critical.Shield.Method.Vary
end
