import PaperAlignment.ShapeSolveCertified
import Critical.TangentThermalRetained
import Critical.MeterSensorPairing

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveSoloOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def Solo (hj : j < endIndex) (X : Bloc) (g H c M' : ℝ) : Prop :=
  ∀ l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b, ∀ hx : b ∈ F.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) → ∀ hl : l ≤ F.grid.k,
      let U := (shapeMotion board (Board.lagged hj) X).response l
      let Z := shapeAdjusted (stageRoom) U (-scanScale X) hl hx (rad 0) X
      ∀ p : Ends, MarkedWindow W (Z (Cubic.Warm.sample p)).tangent p N τ c M' (radiusTime b)
        (Cubic.Warm.reach N*H/(radiusTime b)^3) (insertionRate N*g^2*H/(radiusTime b)^3)

variable {board} {γ D₁ : ℝ}
theorem Solo.direction {hj : j < endIndex} (hh : Solo board hj X w.2.1.2.1 H c M')
    (hs : board.SafeCost) (hp : w ∈ Plate β J A) (ha : board.Pulses)
    (hw : MarkedSchedule (stage) N D₁ γ) (hsc : ShapeScalable board X H D₁)
    (ht : Regime C N τ) (hg : w.2.1.2.1 ≤ 1) (hH : 0 ≤ H) :
    Target board .rows hj X w.2.1.2.1 H c M' := by
  obtain ⟨hg',_,h₁,_⟩ := Room.unmarked_strength hp (board.fit.positive.le.trans board.fit.low)
  have hn := board.fit.positive
  have hm (t : ℝ) :
      insertionRate N*w.2.1.2.1^2*H/(radiusTime t)^3/2 ≤
        Cubic.Warm.reach N*H/(radiusTime t)^3 := by
    have hg₀ : insertionRate N*w.2.1.2.1^2 ≤ 1 :=
      mul_le_one₀ (inv_le_one_of_one_le₀ (one_le_pow₀ hn.le)) (sq_nonneg _)
        (pow_le_one₀ hg'.le hg)
    have h₀' : 1 ≤ Cubic.Warm.reach N :=
      Real.one_le_rpow hn.le (by norm_num)
    have ht' := Alarm.Mass.pos t
    refine (div_le_self (by unfold insertionRate; positivity) (by norm_num : (1:ℝ) ≤ 2)).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hg₀.trans h₀') hH) (by positivity)
  have hn' := zero_le_one.trans hn.le
  refine ⟨?_,?_⟩
  · intro l hl t hx h₂ h₁' p
    exact (hh l hl t hx h₂ h₁' p).direction hn' (hm _)
  intro l hl hl'
  let t := F.grid.logPoint (l+1)
  have ht' : t ∈ Set.Icc (rtime j) (rtime (j+1)) :=
    ⟨((stage).scheduled board.fit board.small hj.le).arc.2.trans
      (F.grid.logPoint_mono (Nat.succ_le_succ hl.1)),
      (F.grid.logPoint_mono hl.2).trans ((stage).scheduled board.fit board.small hj).arc.1⟩
  have u := hh l ⟨hl.1,hl.2.le⟩ t (F.grid.arc_right l) ht' hl'.le
  have v := hh (l+1) ⟨hl.1.trans (Nat.le_succ _),hl.2⟩ t (F.grid.arc_left (l+1)) ht' hl'
  refine ⟨fun p => (u p).direction hn' (hm _),fun p => (v p).direction hn' (hm _),?_⟩
  intro p
  obtain ⟨E,he,hb,hq⟩ := Board.erased hw hs hj hl.2 ha p
  have hu : radiusTime t ≤ 1 := by
    have hr := Real.sqrt_pos.mpr (F.grid.pos (l+1))
    unfold t
    rw [radiusTime,Mesh.logPoint,
      min_eq_left hl',Real.exp_log hr,Real.sq_sqrt (F.grid.pos _).le]
    exact F.grid.unit _ hl'
  rw [rotatedSwitch_entire]
  exact (v p).sub (u p) he (hsc.quiet_price hj ht hl hl' hw p E hq)
    (hw.price h₁ measureReal_nonneg hb (Alarm.Mass.pos t) hu hH)

variable (board)

def kept (hi : k ≤ endIndex) (X : Bloc) {l : ℕ} (hl : l ≤ F.grid.k)
    {t : ℝ} (ht : t ∈ F.grid.arc l) (p : Ends) :=
  Shot.keptMark ((stageRoom).contact hl ht) ((stageRoom).safe l) (inputJet (stageRoom) (rad 0) X l)
    ((shapeMotion board hi X).response l) (v₀ X).2.1 (-scanScale X) p

def Kept (hj : j < endIndex) (X : Bloc) (g H c M' : ℝ) : Prop :=
  ∀ l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b, ∀ hx : b ∈ F.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) → ∀ hl : l ≤ F.grid.k,
      ∀ p : Ends, KeptWindow W (kept board (Board.lagged hj) X hl hx p) p N τ c M' (radiusTime b)
        (Cubic.Warm.reach N*H/(radiusTime b)^3) (insertionRate N*g^2*H/(radiusTime b)^3)

variable {board} {l : ℕ}
theorem ShapeScalable.rejected (h : ShapeScalable board X H (historyExponent m+52))
    (hi : k ≤ endIndex) (hl : l ≤ F.grid.k) {t : ℝ} (ht : t ∈ F.grid.arc l)
    (hr : ReadySwitch (stage))
    (hb : 128*64*exists_physicalHeatVector_norm_le_inverse.choose/β ≤ Real.exp A)
    (hH : 0 ≤ H) (p : Ends)
    (he : (ν₀).real ((stageRoom).safe l)ᶜ ≤ Real.exp (-(32*(historyExponent m+512))*A)) :
    let r := shapeMotion board hi X
    let Z := shapeAdjusted (stageRoom) (r.response l) (-scanScale X) hl ht (rad 0) X
    Capped ν₀ 8 ((Z (Cubic.Warm.sample p)).tangent - kept board hi X hl ht p)
      (Real.exp (-320*A)*H) := by
  intro r Z
  let a := (stageRoom).contact hl ht
  have hh : a.S⁻¹ ≤ Real.exp A^6 := by
    change (RealAxis.HeatSymbol.time (-t))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact (hr.2.2 (stageRoom) hl ht).start
  have hu := Shot.marked_vector a ((stageRoom).observation_time hl ht) q.beta hh hb
  obtain ⟨f,hf,hy⟩ := h.2.2 hi l hl
  have hf' : Bound ν₀ 128 f (Real.exp ((2*historyExponent m+60)*A)*H) :=
    hf.mono (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [historyExponent_nonneg m]) F.pos.le)) hH)
  have hz := (hf'.shorten (by decide : 8 ≤ 128) (by decide) ((stageRoom).safe l)ᶜ).indicator
    ((stageRoom).safe_meas hl).compl
  have hc := exclusion_charge (historyExponent_nonneg m) F.pos.le measureReal_nonneg he hH
  unfold Z shapeAdjusted kept
  rw [Shot.rejected_mark]
  refine Capped.mono (hz.capped.weighted (by positivity : 0 ≤ Real.exp A^14) ?_) hc
  filter_upwards [hy] with z h'
  by_cases hv : z ∈ ((stageRoom).safe l)ᶜ
  · rw [Set.indicator_of_mem hv,Set.indicator_of_mem hv,Real.norm_eq_abs]
    refine (norm_inner_le_norm _ _).trans ?_
    have h₁ : ‖(-scanScale X) • r.response l z‖ ≤ |f z| := by
      rw [neg_smul,norm_neg]
      exact h'.trans (le_abs_self _)
    refine (mul_le_mul (hu z p.1) ((((-scanScale X) • r.response l z) : Op).le_opNorm _ |>.trans
      (mul_le_mul h₁ (hu z p.2) (norm_nonneg _) (abs_nonneg _))) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    ring
  · rw [Set.indicator_of_not_mem hv,norm_zero,Set.indicator_of_not_mem hv,norm_zero,mul_zero]

theorem Kept.solo {hj : j < endIndex}
    (h : Kept board hj X w.2.1.2.1 H c M')
    (hs : board.SafeCost) (hp : w ∈ Plate β J A) (hr : ReadySwitch (stage))
    (hw : ∀ {l : ℕ}, ∀ (hl : l ≤ F.grid.k) {y : ℝ} (hy : y ∈ F.grid.arc l),
      ∃ b : Shot.MotionData (stage) ((shapeMotion board (Board.lagged hj) X).response l),
        b.Transports ((stageRoom).contact hl hy).G ∧ b.Transports ((stageRoom).contact hl hy).fixedG)
    (hsc : ShapeScalable board X H (historyExponent m+52))
    (hb : 128*64*exists_physicalHeatVector_norm_le_inverse.choose/β ≤ Real.exp A)
    (hH : 0 ≤ H) : Solo board hj X w.2.1.2.1 H c M' := by
  intro l hl t hx h₂ h₁ U Z p
  have he : (ν₀).real ((stageRoom).safe l)ᶜ ≤ Real.exp (-(32*(historyExponent m+512))*A) := by
    refine le_trans (measureReal_mono (Set.compl_subset_compl.mpr
      (Shot.later_safe (stageRoom) hl.2))) ?_
    exact (hs _ hj).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (by linarith only [crudePrice_history m])) F.pos.le))
  obtain ⟨_,_,hg,_⟩ := Room.unmarked_strength hp (board.fit.positive.le.trans board.fit.low)
  have he' := hsc.rejected (Board.lagged hj) h₁ hx hr hb hH p he
  have hu : radiusTime t ≤ 1 := by
    have hu := (stageRoom).observation_time h₁ hx
    change RealAxis.HeatSymbol.time (-t) ≤ 1 at hu
    rw [RealAxis.HeatSymbol.time,neg_neg] at hu
    exact hu
  refine (h l hl t hx h₂ h₁ p).restore ?_ he' board.fit.positive.le board.fit.low hg
    (Alarm.Mass.pos t) hu hH
  obtain ⟨q,hq,_⟩ := hw h₁ hx
  have hf := shape_calibrated (stageRoom) board.room U (-scanScale X) h₁ hx
    (rad 0) X (Cubic.Warm.sample p)
  exact (hf.correct hq).1.finite.aestronglyMeasurable

variable {D : ℝ}
variable {t : ℝ} (board)

def shapeSlot (hk : k ≤ endIndex) (X : Bloc) (hl : l ≤ F.grid.k)
    (ht : t ∈ F.grid.arc l) (p : Ends) (z : ℕ → Ω) :=
  let a := (stageRoom).contact hl ht;
  -⟪a.G z (Shot.markedSource a p.1),
    (Shot.markedLeg a z (v₀ X).2.1 (totalMotion board hk X l z)) (Shot.markedSource a p.2)⟫_ℂ

theorem kept_eq (hk : k ≤ endIndex) (X : Bloc) (hl : l ≤ F.grid.k)
    (ht : t ∈ F.grid.arc l) (p : Ends) :
    kept board hk X hl ht p = ((stageRoom).safe l).indicator (shapeSlot board hk X hl ht p) := by
  funext z
  by_cases hs : z ∈ (stageRoom).safe l
  · simp only [kept,Shot.keptMark,Set.indicator_of_mem hs,shapeSlot,totalMotion_eq]
    rfl
  simp only [kept,Shot.keptMark,Set.indicator_of_not_mem hs]

variable {board}
theorem ShapeScalable.slot_upper (h : ShapeScalable board X H D)
    (hi : k ≤ endIndex) (hl : l ≤ F.grid.k) (ht : t ∈ F.grid.arc l)
    (hr : ReadySwitch (stage)) (hβ : 1/β ≤ Real.exp A)
    (hf : (stageRoom).Port hl ht γ) (p : Ends) :
    Capped (ν₀) 128 (kept board hi X hl ht p)
      (24*Real.exp A^28*(3*Real.exp (D*A)*H)) := by
  let a := (stageRoom).contact hl ht
  let v := forward (rad 0) w.2.1.2.1 X
  let L := Real.exp (D*A)*H
  have hk : ‖Trajectory.Body.kinetic (v₀ X).2.1‖ ≤ L :=
    (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans
      ((norm_fst_le v.2).trans ((norm_snd_le v).trans h.1)))
  have hp := (norm_nonneg _).trans hk
  obtain ⟨Y,hY,hy⟩ := (h.2.1 l hl).capped.add (h.2.2 hi l hl) (by decide)
  have hc : Bound ν₀ 128 (fun z => L+Y z) (3*Real.exp (D*A)*H) :=
    ((Bound.constant (x:=L) (Real.norm_of_nonneg hp).le).add hY
      (by decide)).mono (by unfold L;linarith)
  have hh : a.S⁻¹ ≤ Real.exp A^6 := by
    change (RealAxis.HeatSymbol.time (-t))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact (hr.2.2 (stageRoom) hl ht).start
  rw [kept_eq]
  refine hc.capped.weighted (by positivity) ?_
  filter_upwards [hy] with z hz
  by_cases hs : z ∈ (stageRoom).safe l
  · have hu : ‖a.G z‖ ≤ Real.exp A :=
      (a.solve z).choose_spec.2.trans ((div_le_div_of_nonneg_right
        ((stageRoom).observation_time hl ht) q.beta.le).trans hβ)
    have h₁ : ‖Trajectory.Body.kinetic (v₀ X).2.1‖ + ‖totalMotion board hi X l z‖ ≤ ‖L+Y z‖ := by
      refine le_trans (add_le_add hk ?_) (le_abs_self _)
      rw [Set.indicator_of_mem hs] at hz
      exact hz
    have h₂ := (Shot.marked_price a z (v₀ X).2.1 (totalMotion board hi X l z)
        (Real.one_le_exp_iff.mpr F.pos.le) hu ((hr.2.2 (stageRoom) hl ht).bare z) hh).trans
      (mul_le_mul_of_nonneg_left h₁ (by positivity))
    rw [Set.indicator_of_mem hs,shapeSlot,norm_neg]
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul (hf.bounded z p.1)
      (((Shot.markedLeg a z (v₀ X).2.1 (totalMotion board hi X l z)).le_of_opNorm_le h₂ _).trans
        (mul_le_mul_of_nonneg_left (hf.size p.2) (by positivity))) (norm_nonneg _)
      (by positivity)).trans_eq (by ring))
  rw [Set.indicator_of_not_mem hs,norm_zero]
  positivity

theorem kept_measurable (hi : k ≤ endIndex) (X : Bloc) (hl : l ≤ F.grid.k)
    (ht : t ∈ F.grid.arc l) (p : Ends)
    {b : Shot.MotionData (stage) ((shapeMotion board hi X).response l)}
    (hw : b.Transports ((stageRoom).contact hl ht).G) :
    AEStronglyMeasurable (kept board hi X hl ht p) (ν₀) := by
  let U := (shapeMotion board hi X).response l
  let Z := shapeAdjusted (stageRoom) U (-scanScale X) hl ht (rad 0) X
  have hf := shape_calibrated (stageRoom) board.room U (-scanScale X) hl ht (rad 0) X (Cubic.Warm.sample p)
  have he : AEStronglyMeasurable (Z (Cubic.Warm.sample p)).tangent (ν₀) :=
    (hf.correct hw).1.finite.aestronglyMeasurable
  have hh : kept board hi X hl ht p =
      ((stageRoom).safe l).indicator (Z (Cubic.Warm.sample p)).tangent := by
    funext z
    by_cases hz : z ∈ (stageRoom).safe l
    · simp only [kept,Shot.keptMark,Set.indicator_of_mem hz]
      unfold Z shapeAdjusted
      rw [Shot.adjusted_read _ _ _ _ _ _ _ _ _ hz]
    simp only [kept,Shot.keptMark,Set.indicator_of_not_mem hz]
  rw [hh]
  exact he.indicator ((stageRoom).safe_meas hl)

end ShapeGauges
end Critical.Shield.Method.Vary
end
