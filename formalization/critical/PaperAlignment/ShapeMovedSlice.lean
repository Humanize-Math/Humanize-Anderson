import PaperAlignment.ShapeMovedSubtract
import PaperAlignment.ShapeJumpRetained
import Critical.TangentThermalFreshCharge
import Critical.TangentThermalFreshSlice
import Critical.TangentSlotPulseShot

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedSliceOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedSliceSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedSliceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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

variable {lo D : ℕ}
def hitSum (hk : k ≤ endIndex) (X : Bloc) (i D : ℕ)
    (x : UnitTorus) (z : ℕ → Ω) :=
  ∫ t, ∑ p ∈ board.batch hk i, Board.hits D x t p * ‖(shapeMotion board hk X).perturb.term t p z‖

def hit_list (hk : k ≤ endIndex) (X : Bloc)
    (hi : lo ≤ i) (D : ℕ) (x : UnitTorus) :
    board.shapeWindowList hk X lo D (hitSum board hk X i D x) where
  S := board.batch hk i
  hs := Finset.filter_subset _ _
  after _ hp := hi.trans (Finset.mem_filter.mp hp).2
  L := Board.hits D x
  measured := hits_meas D x
  size t p _ := hits_size D x t p
  x := x
  near t p _ h := by
    unfold Board.hits at h
    exact of_not_not fun hb => h (if_neg hb)
  value := rfl

theorem hits_integrable (hk : k ≤ endIndex) (X : Bloc) (D : ℕ) (x : UnitTorus) :
    ∀ᵐ z ∂ν₀, ∀ i, Integrable (fun t => ∑ p ∈ board.batch hk i,
      Board.hits D x t p * ‖(shapeMotion board hk X).perturb.term t p z‖) volume := by
  filter_upwards [term_integrable board hk X] with z hz
  intro i
  refine integrable_finset_sum _ (fun p h => ?_)
  have hu := hz p (Finset.mem_filter.mp h).1
  exact hu.norm.bdd_mul (hits_meas D x p).aestronglyMeasurable
    ⟨1,fun t => hits_size D x t p⟩

theorem hits_measured (hk : k ≤ endIndex) (X : Bloc) (i D : ℕ) (x : UnitTorus) :
    Measurable (hitSum board hk X i D x) := by
  let V := (shapeMotion board hk X).perturb
  let Z (p) (q : (ℕ → Ω) × UnitTorus) := V.term q.2 p q.1
  have hm (p) : StronglyMeasurable (Z p) :=
    measured_term W (shapeMotion board hk X).measures ((board.pairs hk).stencil (endLevel)) p
  have he : StronglyMeasurable (fun q : (ℕ → Ω) × UnitTorus =>
      ∑ p ∈ board.batch hk i, Board.hits D x q.2 p * ‖Z p q‖) := by
    exact Finset.stronglyMeasurable_sum _ fun p _ =>
      ((hits_meas D x p).comp measurable_snd).stronglyMeasurable.mul (hm p).norm
  exact he.integral_prod_right'.measurable

private theorem upper_cell {I₁ : Type} (S : Finset I₁) (F : I₁ → ℝ) :
    ∃ ρ : ℝ, ∀ e ∈ S, F e ≤ ρ := by
  obtain ⟨ρ,hρ⟩ := (S.finite_toSet.image F).bddAbove
  exact ⟨ρ,fun e he => hρ (Set.mem_image_of_mem F he)⟩

theorem hits_bound (hk : k ≤ endIndex) (X : Bloc) (i : ℕ) (x : UnitTorus)
    (hA : Price A D 16) (hw : w ∈ Plate β J A) (hn : (k:ℝ) ≤ A)
    (hcal : board.Certified) (hh : 0 ≤ H)
    (hr : ∀ l, i ≤ l → l < k → ∀ t, Bound ν₀ 128 ((motionRows board X k l).read t) H) :
    Bound ν₀ 128 (hitSum board hk X i D x) (A^(4*D+15)*H+2*Real.exp (-(16:ℝ)*A)) := by
  let b := hit_list board hk X (le_refl i) D x
  obtain ⟨ρ,hρ⟩ := upper_cell b.S (fun e => (board.pairs hk).radius e.1)
  have he := board.shapeOffsetBill hk X b.S b.hs b.L b.measured b.x D 16 hA hw hn
    (fun l _ hl => hcal _ hl) hh (le_refl (Real.exp (10*A)))
    (add_nonneg (le_refl (0:ℝ)) (le_refl (0:ℝ))) b.size b.near
    (ρ:=ρ) (fun t p hp _ _ => hr _ (b.after _ hp) p.1.1.1.isLt (place p.1 t))
    (fun _ p hp _ h => False.elim (not_lt.mpr (hρ p hp) h))
  have hv := b.value
  dsimp only at hv he
  rw [←hv] at he
  have hg := he.bound (by decide) (hits_measured board hk X i D x)
  exact hg.mono (by simp only [add_zero,mul_zero,zero_add,two_mul,add_assoc,le_refl])

def heatSlice (hk : k ≤ endIndex) (X : Bloc) (i D : ℕ)
    (x : UnitTorus) (z : ℕ → Ω) : D₀ :=
  ∫ t, ∑ e ∈ board.batch hk i,
    Board.hits D x t e • ((shapeMotion board hk X).perturb.term t e z)

theorem slice_bound (hk : k ≤ endIndex) (X : Bloc) (i D : ℕ)
    (x : UnitTorus) :
    ∀ᵐ z ∂ν₀, ‖heatSlice board hk X i D x z‖ ≤ hitSum board hk X i D x z := by
  filter_upwards [hits_integrable board hk X D x] with z hz
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (.of_forall fun _ => norm_nonneg _) (hz i) (.of_forall fun t => ?_))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ Board.hits D x t e by unfold Board.hits;split <;> norm_num)]

theorem slice_integrable (hk : k ≤ endIndex) (X : Bloc) (i D : ℕ)
    (x : UnitTorus) :
    ∀ᵐ z ∂ν₀, Integrable (fun t => ∑ e ∈ board.batch hk i,
      Board.hits D x t e • ((shapeMotion board hk X).perturb.term t e z)) volume := by
  filter_upwards [term_integrable board hk X] with z hz
  refine integrable_finset_sum _ (fun p h => ?_)
  have hu := hz p (Finset.mem_filter.mp h).1
  refine hu.norm.mono' ((hits_meas D x p).aestronglyMeasurable.smul hu.aestronglyMeasurable)
    (.of_forall fun t => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hits_size _ _ _ _)

def heatRemainder (hk : k ≤ endIndex) (hi : i ≤ k) (X : Bloc) (D : ℕ)
    (x : UnitTorus) (z : ℕ → Ω) : D₀ :=
  (shapeMotion board hk X).perturb.average volume z -
    (shapeMotion board (hi.trans hk) X).perturb.average volume z - heatSlice board hk X i D x z

theorem heat_remainder (hk : k ≤ endIndex) (hi : i ≤ k) (X : Bloc) (D : ℕ)
    (x : UnitTorus) :
    ∀ᵐ z ∂ν₀, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (T : D₀ →L[ℝ] V),
      (∀ e ∈ board.batch hk i, ∀ᵐ t ∂(volume : Measure UnitTorus), Board.hits D x t e = 0 →
        T ((shapeMotion board hk X).perturb.term t e z) = 0) →
      T (heatRemainder board hk hi X D x z) = 0 := by
  classical
  filter_upwards [prefix_average board hi hk X,term_integrable board hk X,slice_integrable board hk X i D x]
    with z he hf hg
  intro V _ _ _ T hT
  let F := (shapeMotion board hk X).perturb
  have hu : Integrable (fun t => ∑ e ∈ board.batch hk i, F.term t e z) volume :=
    integrable_finset_sum _ (fun e h => hf e (Finset.mem_filter.mp h).1)
  have he' : ∀ᵐ t ∂(volume : Measure UnitTorus), ∀ e ∈ board.batch hk i,
      Board.hits D x t e = 0 → T (F.term t e z) = 0 :=
    (ae_ball_iff (board.batch hk i).countable_toSet).mpr hT
  rw [heatRemainder,he,heatSlice,map_sub,←T.integral_comp_comm hu,←T.integral_comp_comm hg,sub_eq_zero]
  refine integral_congr_ae (he'.mono fun t ht => ?_)
  dsimp only
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun e hv => ?_
  by_cases h : Board.hits D x t e = 0
  · rw [h,zero_smul,map_zero]
    exact ht e hv h
  have h₁ : Board.hits D x t e = 1 := by
    unfold Board.hits at h ⊢
    split
    · rfl
    · rename_i hn
      exact False.elim (h (if_neg hn))
  rw [h₁,one_smul]

theorem charged_hits (hr : board.ShapeRetention) (hs : board.SafeCost) (hk : k ≤ endIndex)
    (hw : w ∈ Plate β J A) (hn : (k:ℝ) ≤ A)
    (hc : board.Certified) (hm : |M| ≤ A) (hA : Price A D 16)
    (hv : ‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hx : forward (rₓ) w.2.1.2.1 X ≠ 0)
    (hd : ∀ l, i ≤ l → l < k → (d₀).rows.D l X ≤ A^r * H)
    (x : UnitTorus) :
    Bound ν₀ 128 (fun z => Shot.factor A (rₓ) w.2.1.2.1 X * hitSum board hk X i D x z)
      (A^((4*D+15)+(r+13)+1)*H) := by
  have ha : 4 ≤ A := by linarith only [(stage).large]
  have hh := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hv) (Real.exp_pos _)
  have hf := (balancing_norm (stage).pos.le hx).trans hv
  have hp : 0 < Shot.factor A (rₓ) w.2.1.2.1 X := Shot.factor_pos _ _ _ _
  have he := hits_bound board hk X i x hA hw hn hc
    (div_nonneg (mul_nonneg (pow_nonneg (stage).pos.le (r+13)) hh) hp.le)
    (fun l hl hl' t => (board.shapeRetainedRow hr hs hk hl' hh hv hf t).mono
      (div_le_div_of_nonneg_right
        (segment_price hm ha board.fit.positive.le board.fit.low hh (hd l hl hl')) hp.le))
  have h := he.scale (Shot.factor A (rₓ) w.2.1.2.1 X)
  rw [Real.norm_of_nonneg hp.le] at h
  exact h.mono (fresh_scale ha hh hp hf)


open Shot
open scoped ComplexConjugate
variable {γ t : ℝ}
theorem heat_miss_raw (hk : k ≤ endIndex) (X : Bloc)
    (hg : board.ThermalRadii hk i l D R) (x t : UnitTorus) {p : Links N A τ k}
    (hp : p ∈ board.batch hk i) (hmiss : Board.hits D x t p = 0) :
    ∀ᵐ z ∂ν₀, ∀ b ≤ l, ∀ y, dist y x ≤ R →
      (stageRoom).bareSpot (π₀) b ((shapeMotion board hk X).perturb.term t p z) y = 0 := by
  let V := (shapeMotion board hk X).perturb
  let B := (board.pairs hk).stencil (endLevel)
  let Y := (shapeMotion board hk X).measures
  obtain ⟨hp',hi⟩ := Finset.mem_filter.mp hp
  have he : A^D/lattice N A τ k p.1.1.1 ≤ dist x (place p.1 t) := by
    by_contra! h
    simp only [Board.hits,if_pos h,one_ne_zero] at hmiss
  filter_upwards [(Y.realize W B).identity p.1 t] with z hz
  intro b hb y hy
  let c := (stageRoom).channels b (Fin.last b)
  have hm : p ∉ Lattice.hits (lattice N A τ k) (annulus N τ) y t (A^D/2) := by
    intro hu
    have hu' := (Finset.mem_filter.mp hu).2
    have h₁ := dist_triangle x y (place p.1 t)
    rw [dist_comm x y] at h₁
    have hr := (he.trans h₁).trans_lt (add_lt_add_of_le_of_lt (hy.trans (hg.span p.1.1.1 hi)) hu')
    rw [← add_div,add_halves] at hr
    exact (lt_irrefl _ hr)
  obtain ⟨hf,hu⟩ := Lattice.far (level:=fun a => level (stage) N τ a)
    (board.grids hk) (endLevel) b c y t hg.grid (hg.width b hb) p hp' hm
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

theorem heat_miss (hk : k ≤ endIndex) (X : Bloc)
    (hg : board.ThermalRadii hk i l D R) (x : UnitTorus) {p : Links N A τ k}
    (hp : p ∈ board.batch hk i) :
    ∀ᵐ z ∂ν₀, ∀ᵐ t ∂(volume : Measure UnitTorus), Board.hits D x t p = 0 →
      ∀ b ≤ l, ∀ y, dist y x ≤ R →
      (stageRoom).bareSpot (π₀) b ((shapeMotion board hk X).perturb.term t p z) y = 0 := by
  letI : MeasurableSpace (D₀) := borel _
  letI : BorelSpace (D₀) := ⟨rfl⟩
  let V := (shapeMotion board hk X).perturb
  let T (a : (ℕ → Ω) × UnitTorus) := V.term a.2 p a.1
  let U := {u : D₀ | ∀ b ≤ l, ∀ y, dist y x ≤ R →
    (stageRoom).bareSpot (π₀) b u y = 0}
  have hh : Measurable T :=
    (Even.Pieces.measured_term W (shapeMotion board hk X).measures
      ((board.pairs hk).stencil (endLevel)) p).measurable
  have hm : MeasurableSet {a : (ℕ → Ω) × UnitTorus |
      Board.hits D x a.2 p = 0 → T a ∈ U} := by
    simp only [imp_iff_not_or]
    exact (measurableSet_eq_fun ((hits_meas D x p).comp measurable_snd)
      measurable_const).compl.union ((board.guard_closed x l R).measurableSet.preimage hh)
  refine (Measure.ae_ae_comm (p:=fun z t => Board.hits D x t p = 0 → T (z,t) ∈ U) hm).mpr ?_
  filter_upwards with t
  by_cases he : Board.hits D x t p = 0
  · exact (heat_miss_raw board hk X hg x t hp he).mono fun _ hz _ => hz
  · exact .of_forall fun _ h => (he h).elim


theorem spot_remainder (hk : k ≤ endIndex) (X : Bloc) (hi : i ≤ k)
    (hg : board.ThermalRadii hk i l D R) (x : UnitTorus) :
    ∀ᵐ z ∂ν₀, ∀ b ≤ l, ∀ y, dist y x ≤ R →
      (stageRoom).bareSpot (π₀) b (heatRemainder board hk hi X D x z) y = 0 := by
  have ht := (ae_ball_iff (board.batch hk i).countable_toSet).mpr
    (fun p hp => heat_miss board hk X hg x hp)
  filter_upwards [heat_remainder board hk hi X D x,ht] with z hz ht'
  intro b hb y hy
  let c := (stageRoom).channels b (Fin.last b)
  let T := c.signal.subtypeL.comp (c.lift.comp ((π₀) b))
  let V : D₀ →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ y).comp T
  exact hz V fun p hp => (ht' p hp).mono fun _ hv he => hv he b hb y hy

def changeResponse (X : Bloc) (hi : i ≤ endIndex) (hj : j ≤ endIndex)
    (l : ℕ) (z : Z₀) :=
  ((Shot.factor A (rₓ) w.2.1.2.1 X:ℝ):ℂ) •
    ((shapeMotion board hi X).response l z - (shapeMotion board hj X).response l z)

theorem split_response (hk : k ≤ endIndex) (X : Bloc) (hi : i ≤ k)
    (l D : ℕ) (x : UnitTorus) (z : ℕ → Ω) :
    let U := (stageRoom).jointRate (π₀) l z
    let σ := Shot.factor A (rₓ) w.2.1.2.1 X
    changeResponse board X (hi.trans hk) hk l z + (σ:ℂ) • U (heatSlice board hk X i D x z) =
      -(σ:ℂ) • U (heatRemainder board hk hi X D x z) := by
  intro U σ
  let V := (shapeMotion board hk X).perturb.average volume z
  let F := (shapeMotion board (hi.trans hk) X).perturb.average volume z
  change (σ:ℂ) • (U F - U V) + _ =
    -(σ:ℂ) • U (V-F-heatSlice board hk X i D x z)
  rw [map_sub,map_sub,neg_smul,smul_sub,smul_sub,smul_sub]
  abel

theorem shifted_support {D : ℕ} {S : ℝ} (hS : (stage).grid.t l ≤ S) (hk : k ≤ endIndex) (X : Bloc) (hi : i ≤ k)
    (hl : l ≤ (stage).grid.k) (hn : 1 ≤ (⌊A⌋₊:ℝ)) (p : Ends)
    (hg : board.ThermalRadii hk i l D (pulseRadius (stage) l S)) :
    ∀ᵐ z ∂ν₀, (stageRoom).frozenGood l z → ∀ f g : Dᵣ,
      Screen.Supported f (testing (A^2*Real.sqrt S) p.1) →
      Screen.Supported g (testing (A^2*Real.sqrt S) p.2) →
      ⟪(f:H₀),(stageRoom).frozenNoise (π₀) l z (heatRemainder board hk hi X D p.2 z) (g:H₀)⟫_ℂ = 0 := by
  have hr : Real.sqrt ((stage).grid.t l) ≤ A^2*Real.sqrt S :=
    (Real.sqrt_le_sqrt hS).trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ (hn.trans (Nat.floor_le (stage).pos.le))))
  filter_upwards [spot_remainder board hk X hi hg p.2, (stageRoom).muted_noise (π₀) hl hn,
    (stageRoom).telescope_noise (π₀) hl] with z hz ht ht'
  intro hs f g hf hh
  let u := heatRemainder board hk hi X D p.2 z
  exact silent_cross hl hr (ht hs u p.2 _ hz) _ (fun j => (stageRoom).incidence (π₀) j z u)
    (ht' hs u l le_rfl) hf hh


theorem pulse_silent (hk : k ≤ endIndex) (X : Bloc) (hi : i ≤ k)
    (hl : l ≤ (stage).grid.k) (ht : t ∈ (stage).grid.arc l) (hn : 1 ≤ (⌊A⌋₊:ℝ))
    (p : PT) (hg : board.ThermalRadii hk i l D (pulseRadius (stage) l ((stageRoom).contact hl ht).S))
    (hγ : 0 < γ) (hL₀ : 0 < L) (hp : ∀ z x, WarmLeg ((stageRoom).contact hl ht) z x A L γ) :
    ∀ᵐ z ∂ν₀, (stageRoom).frozenGood l z →
      (stageRoom).frozenNoise (π₀) l z = (stageRoom).jointRate (π₀) l z →
      let a := (stageRoom).contact hl ht
      let V := changeResponse board X (hi.trans hk) hk l
      let U := (stageRoom).jointRate (π₀) l z
      let H := Shot.factor A (rₓ) w.2.1.2.1 X*hitSum board hk X i D p.2 z
      ‖pulseChange a 0 V p z‖ ≤ ‖board.pulseLine a l z p‖*H +
        3*(L/a.S)*((L/a.S)*Real.exp (-(γ*A^2)))*(‖V z‖+‖U‖*H) := by
  filter_upwards [shifted_support board (l:=l) ((stage).grid.onArc hl ht).before hk X hi hl hn p hg, slice_bound board hk X i D p.2] with z hz he
  intro hs hm a V U H
  let σ := Shot.factor A (rₓ) w.2.1.2.1 X
  have hσ : 0 ≤ σ := (Shot.factor_pos _ _ _ _).le
  let e := heatSlice board hk X i D p.2 z
  obtain ⟨hb₁,f,hf,hf'⟩ := hp z p.1
  obtain ⟨hb₂,g,hg,hg'⟩ := hp z p.2
  have hx : ⟪(f:H₀),(V z+(σ:ℂ) • U e) (g:H₀)⟫_ℂ = 0 := by
    have hu : ⟪(f:H₀),(stageRoom).jointRate (π₀) l z (heatRemainder board hk hi X D p.2 z)
        (g:H₀)⟫_ℂ = 0 := by
      rw [←hm]
      exact hz hs f g hf hg
    unfold V σ U e
    rw [split_response board]
    rw [ContinuousLinearMap.smul_apply,inner_smul_right,hu,mul_zero]
  have hS := a.positive
  have hL : (L/a.S)*Real.exp (-(γ*A^2)) ≤ (L/a.S) :=
    mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hb := silent_total_fee (L:=(L/a.S)) (E:=(L/a.S)*Real.exp (-(γ*A^2)))
    (by positivity) (by positivity) hL hb₁ hb₂ hf' hg' σ (V z) (U e) hσ hx
  rw [pulseChange,Pi.zero_apply,sub_zero]
  refine hb.trans (add_le_add ?_ ?_)
  · change σ*‖board.pulseLine a l z p e‖ ≤ _
    exact (mul_le_mul_of_nonneg_left (((board.pulseLine a l z p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left he (norm_nonneg _))) hσ).trans_eq
        (by unfold H σ;ring)
  have he' : σ*‖U e‖ ≤ ‖U‖*H :=
    (mul_le_mul_of_nonneg_left ((U.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left he (norm_nonneg _))) hσ).trans_eq
      (by unfold H σ;ring)
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl ‖V z‖) he')
    (show 0 ≤ 3*(L/a.S)*((L/a.S)*Real.exp (-(γ*A^2))) by positivity))


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end