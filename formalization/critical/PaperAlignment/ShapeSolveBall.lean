import PaperAlignment.ShapeSolveCertified
import Critical.SpatialRestartRelayProfile
import PaperAlignment.ShapeJumpCube

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveBallOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Shot.Backheat Room
local notation "σ₀" => scanScale X

variable {o p' : ℕ}

theorem fed_packed {μ : Measure (ℕ → Ω)} (hμ : μ ≤ ν₀)
    (hj : j ≤ endIndex) (X : Bloc) (hp : p' ≠ 0)
    (hS : (board.site hj).S ≤ A^o*(stage).startTime) {D : ℝ} (hd : 0 ≤ D)
    (hb : ‖kinetic (forward (rad 0) w.2.1.2.1 X).2.1‖ ≤ D)
    (hT : Even.Capped μ p' (inputJet (stageRoom) (rad 0) X (indices j)) (D/(stage).startTime))
    (hU : Even.Capped μ p' (fedValue board hj X (level (stage) N τ j)) (D/(stage).startTime)) :
    Even.Capped μ p' (board.shapeRow hj X) ((4/β^2 / (board.site hj).S)*(orbital (stage) o *D)) := by
  let a := board.site hj
  let V := forward (rad 0) w.2.1.2.1 X
  have hu : a.S ≤ 1 := under ((board.radius_upper hj).trans (by linarith only [F.pos]))
  have hi := a.positive
  have h₁ := F.pos
  have h₂ := q.beta
  have h₃ := q.setup.bound
  have h₄ := (stage).startTime_pos
  let E := 8*(β+q.setup.potential*A^o+1)
  have he : 0 ≤ E*D := by unfold E; positivity
  have h₅ : 8*(β+q.setup.potential/(stage).startTime*a.S+1)*‖kinetic V.2.1‖ ≤ E*D := by
    refine mul_le_mul ?_ hb (norm_nonneg _) (by unfold E; positivity)
    have hh : q.setup.potential/(stage).startTime*a.S ≤ q.setup.potential*A^o :=
      (mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ q.setup.potential/(stage).startTime)).trans_eq
        (by field_simp;ring)
    unfold E
    linarith only [hh]
  obtain ⟨Y,hY,hy⟩ := hT.add hU hp
  have h₆ := (((Even.Bound.constant (le_of_eq (Real.norm_of_nonneg he))
    (μ:=ν₀)).mono_measure hμ).add (hY.scale a.S) hp).scale (4/β^2/a.S)
  rw [Real.norm_of_nonneg hi.le,Real.norm_of_nonneg (by positivity : 0 ≤ 4/β^2/a.S)] at h₆
  have h₇ : a.S*(D/(stage).startTime + D/(stage).startTime) ≤ 2*A^o*D := by
    refine (mul_le_mul_of_nonneg_right hS (by positivity)).trans_eq ?_
    field_simp
    ring
  refine ⟨_,h₆.mono (mul_le_mul_of_nonneg_left (le_trans (add_le_add_left h₇ _)
    (le_of_eq ?_)) (by positivity)),?_⟩
  · unfold E orbital;ring
  filter_upwards [hy] with z hz
  change ‖board.shapeRow hj X z‖ ≤ (4/β^2/a.S)*(E*D+a.S*Y z)

  let r := (stage).scheduled board.fit board.small hj
  refine (Reading.short_sandwich a z hu ((stageRoom).bounded r.bound (restore W z))
    V.2.1 (totalMotion board hj X (indices j) z)).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add h₅ (mul_le_mul_of_nonneg_left hz hi.le))
    (by positivity)

theorem fed_packed_row (hs : board.SafeCost) (hk : k ≤ endIndex) (X : Bloc) (hn₀ : 0 < scanScale X) (hj : j < k)
    {D : ℝ} {p : ℕ} (hP : 128 ≤ p)
    (hu' : Even.Capped (board.pointLaw j) p (board.shapeRow (hj.le.trans hk) X) D)
    (hv' : Even.Capped ν₀ p (board.shapeRow (hj.le.trans hk) X)
      (Real.exp (24*A)*D)) (u : UnitTorus) :
    Even.Bound ν₀ p ((motionRows board X k j).read u)
      (Shot.readingCost (M*Real.log N) * (board.site (hj.le.trans hk)).S *
        (3*D) / scanScale X) := by
  let c := scanScale X
  have hc : 0 < c := hn₀
  let i := hj.le.trans hk
  let q₁ := (stage).scheduled board.fit board.small i
  let T := board.shapeRow i X
  let ℓ := M*Real.log N
  let a := board.site i
  have hu : a.S ≤ 1 := under ((board.radius_upper i).trans (by linarith only [F.pos]))
  have hn := a.positive
  have hd := Shot.readingCost_pos ℓ
  have hp : p ≠ 0 := by omega
  let S := (stageRoom).safe (level (stage) N τ j)
  have hS : MeasurableSet S := (stageRoom).safe_meas q₁.bound
  have ha := board.shapeRow_mem i X
  have hhi : Even.Bound ν₀ p (S.indicator T) D := (hu'.bound ha).indicator hS
  have he : ‖∫ b, T b ∂ν₀‖ ≤ 2*D := by
    obtain ⟨Y,hY,hy⟩ := hv'
    have h₁ : Even.Bound (board.pointLaw j) 128 T D :=
      ((hhi.limit hP).mono_measure (Measure.restrict_le_self (s:=S))).major ha (by
        filter_upwards [ae_restrict_mem hS] with z hz
        rw [indicator_of_mem hz])
    have h₂ : Even.Capped ν₀ 128 T (Real.exp (24*A)*D) := ⟨Y,hY.limit hP,hy⟩
    refine (h₂.safe_mean hS h₁).trans ?_
    have h₃ : Real.sqrt ((ν₀).real Sᶜ) ≤ Real.exp (-(24*A)) := by
      refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,(hs j i).trans ?_⟩
      rw [sq,←Real.exp_add,Real.exp_le_exp]
      have h₄ : 108+2*historyExponent m ≤ crudePrice m := le_max_right _ _
      nlinarith only [mul_le_mul_of_nonneg_right h₄ F.pos.le,
        mul_nonneg (historyExponent_nonneg m) F.pos.le,F.pos]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₃
      (mul_nonneg (Real.exp_pos _).le hu'.pos))).trans_eq ?_
    rw [←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul,two_mul]
  have hh : ∀ᵐ z ∂ν₀, ‖(motionRows board X k j).read u z‖ ≤
      (Shot.readingCost ℓ*a.S/c) * ‖S.indicator T z - ∫ b, T b ∂ν₀‖ := by
    filter_upwards [motionRows_eq board hk X hj] with z hz
    rw [hz u,Real.norm_eq_abs]
    by_cases h : z ∈ board.good
    · rw [indicator_of_mem h, indicator_of_mem (show z ∈ S from board.safe _ (hj.trans_le hk) h)]
      refine (Shot.trim_self _ _).trans ?_
      rw [abs_div,abs_of_pos hn₀,div_mul_eq_mul_div]
      rw [norm_sub_rev]
      exact div_le_div_of_nonneg_right
        (q₁.cube_cost (stageRoom) hu (board.fit.pos i) ℓ ((∫ b, T b ∂ν₀) - T z) u) hc.le
    rw [indicator_of_not_mem h,abs_zero]
    positivity
  have hme : Measurable ((motionRows board X k j).read u) :=
    (motionRows board X k j).measured.comp (measurable_const.prodMk measurable_id)
  refine ((hhi.sub (Even.Bound.constant he) hp).weighted (by positivity)
    hme.aestronglyMeasurable hh).mono (le_of_eq ?_)
  rw [div_mul_eq_mul_div]
  ring

theorem fed_linear_motion (hw : w ∈ Plate β J A) (hφ : 2*(Critical.TwoLoop.Return.FinitePart.segment φ ψ r₀.val r₀.property).radius ≤ A)
    (hm : m.d.φ.radius ≤ A) (hk : k ≤ endIndex) (hn₀ : 0 < scanScale X) (hc : (k:ℝ) ≤ A)
    (hb : ∀ i < k, ∀ hi : i ≤ endIndex, board.Calibrated hi)
    (hl : l ≤ F.grid.k) (hs : ‖push (endLevel) ((stageRoom).channels l)‖ ≤ A/(stage).startTime)
    (hp : p' ≠ 0) (hD : 0 ≤ D)
    (hq : ∀ i < k, ∀ t, Even.Bound ν₀ (2*p') ((motionRows board X k i).read t) (D/σ₀)) :
    Even.Capped ν₀ (2*p') (fedValue board hk X l)
      (prefixRate m l * ((A^17 * (A/(stage).startTime)) *
        (Real.exp (8*A/(2*p')) * (4*A*((D+D)+Even.linearPair p'*(D+D)))))) := by
  let V := shapeMotion board hk X
  have ha := F.pos
  have hu : 0 < σ₀ := hn₀
  have hr : 0 ≤ Even.linearPair p' := zero_le_one.trans (Even.linearPair_one p')
  obtain ⟨ht,hv⟩ := board.template hk hc
  let den (i : Fin k) := ((stage).scheduled board.fit board.small (i.isLt.le.trans hk)).denominator (stageRoom)
  let b := scan (motionRows board X k) N τ k
  let a := (stageRoom).channels (endLevel)
  let c := (stageRoom).channels l
  have h₁ : ∀ i : Fin k, Real.exp (-(4*A)) ≤ |den i| :=
    fun i => ((stage).scheduled board.fit board.small (i.isLt.le.trans hk)).denominator_lower (stageRoom)
  have he := linear_average W (ρ:=(V.offset:Measure UnitTorus)) (n:=endLevel)
    (level:=fun i => level (stage) N τ i) (den:=den) (hd:=h₁) (c:=c)
    (board.grids hk) b a (sq_pos_of_pos ha) ht (board.spread_channel hk hw hφ hm hl) hp
    (div_nonneg hD hu.le) (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) ha.le)
    (fun i t => hq i.1.1 i.1.1.isLt (place i t)) (board.pricing hw hk hb)
    (by linarith only [(stage).large])
  have hg := prefixRate_nn m l
  refine (he.capped.weighted (mul_nonneg hu.le hg) ?_).mono ?_
  · filter_upwards [(stageRoom).prefix_cost (coord ((endLevel)+1)) hl] with z hz
    change ‖σ₀ • V.response l z‖ ≤ _
    refine (_root_.norm_smul_le (σ₀) (V.response l z)).trans ?_
    rw [Real.norm_of_nonneg hu.le,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hz _) hu.le
  let f := Real.exp (8*A/(2*p')) * (4*A*((D+D)+Even.linearPair p'*(D+D)))
  have hf : 0 ≤ f := by unfold f; positivity
  have hd := (stage).startTime_pos
  refine le_trans (b:=prefixRate m l * ((volumePrice k (annulus N τ) (A^2) *
    ‖push (endLevel) c‖)*f)) (le_of_eq ?_) ?_
  · change σ₀ * prefixRate m l * ((volumePrice k (annulus N τ) (A^2) * ‖push (endLevel) c‖) *
      (Real.exp (8*A/(2*p')) * (4*A * ((D/σ₀+D/σ₀)+Even.linearPair p'*(D/σ₀+D/σ₀))))) = _
    unfold f
    field_simp
    ring
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul hv hs (norm_nonneg (push (endLevel) c)) (by positivity)) hf) hg

end ShapeGauges
end Critical.Shield.Method.Vary
end
