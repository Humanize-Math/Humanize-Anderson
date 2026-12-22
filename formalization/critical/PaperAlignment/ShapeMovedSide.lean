import PaperAlignment.ShapeMovedTrack
import Critical.AnnulusFreeRareSide

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedSideOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedSideSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedSideBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Shot.Thermal Shot.Backheat Room
open Trajectory (direction)
open TwoLoop.Return.Difference
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {l n r o : ℕ} {L : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]
local notation "π₀" => coord (endLevel+1)
local notation "Dᵣ" => UnitTorusDomain
local notation "ρ₀" => TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)

open Shot
theorem report_outside (hd : DecisionJets W (ρ₀) m B) (hs : board.DecisionSignals)
    (hi : i ≤ endIndex) (hk : k ≤ endIndex) (hj : j ≤ endIndex)
    (hv : Full board X 128 H c)
    (hr : ReadySwitch (stage)) (hβ : 1/β ≤ Real.exp A)
    (hil : indices i ≤ indices k) (p : Ends)
    {Q : Set Z₀} (hQ : MeasurableSet Q)
    (hsafe : Q ⊆ (stageRoom).safe (indices k))
    (hrest : ∀ z ∈ Q, ∀ x ∈ ({p.1,p.2}:Set UnitTorus),
       Rest (stageRoom) (indices i) (indices k) x (A^2*rad k) z)
    (a : PulseLensCharges q)
    (hp : Alarm.Thermal.Slender (rtime k)) (hb : 4*(board.site hi).S ≤ (board.site hk).S)
    {Y : ℝ} (hrow : HeatRows ((ν₀).restrict Q) (current board hi hj X) (board.site hi).positive Y)
    (hc : ∀ u : Ends, dist u.1 p.1 + dist u.2 p.2 < R/1000 →
      Capped ((ν₀).restrict Q) 128 (fun z => Reading.report (board.site hi).positive (current board hi hj X z) u)
        (quietRate a.κ R (rad k)*Y)) :
    Capped ((ν₀).restrict Q) 128 (fun z => Reading.report (board.site hk).positive (current board hk hj X z) p)
      (2*relayPrice a A c H (board.site hi).S (rad k) Y R) := by
  let b := board.site hi
  let a' := board.site hk
  let f := chilled a' b
  let g := traceEntry board hi hj X (f p.1) (f p.2)
  have ht := board.fit.pos hk
  have ht₀ : a'.S = (rad k)^2 := by
    change Real.exp (- -Real.log (rad k))^2 = _
    rw [neg_neg,Real.exp_log ht]
  have hu : rad k ≤ 1 := (Real.exp_log ht).symm.trans_le hp.1
  have hb' : b.S ≤ a'.S := by unfold b a'; linarith only [hb,(board.site hi).positive]
  have τi := (stage).scheduled board.fit board.small hi
  have τk := (stage).scheduled board.fit board.small hk
  have hl := a.legs (stageRoom) τi.bound τk.bound τi.arc τk.arc hp hb
  simp only [Real.exp_log ht] at hl
  obtain ⟨hl₁,_⟩ := hl
  have ht' := relay_approx board hd hs hi hk hj hv hr hβ hil p hQ hsafe hrest hu a.hD a.hγ
    a.hL a.hκ (a.shell (stageRoom) τk.bound τk.arc hp) hl₁ (fun {_ _} hz => by
      exact a.patch (stageRoom) hil τk.bound τi.arc τk.arc hp (by rw [Real.exp_log ht]; exact hz) hb')
  have hL := hrow.suppressed (x:=p.1) (y:=p.2) (F:=f p.1) (G:=f p.2)
    hc a.hκ ht hu (div_nonneg a.hL (sq_nonneg _)) (div_nonneg a.hL (sq_nonneg _))
    (.of_forall (hl₁ p.1)) (.of_forall (hl₁ p.2))
  have he : b.base^2 ≤ b.S^2 := by
    apply pow_le_pow_left₀ b.base_pos.le
    rw [b.base_eq]
    linarith only [Real.add_one_le_exp (-b.S)]
  have he' : Capped ((ν₀).restrict Q) 128 g (legCost a.hκ a.L (rad k) b.S Y R) :=
    (scale_result b.positive he hL).mono (legCost_one b.positive ht a.hκ hrow.nonneg a.L R)
  have hh : Capped ((ν₀).restrict Q) 128
      (fun z => ((a'.S^3:ℝ):ℂ)*g z)
      (((rad k)^2)^3 * legCost a.hκ a.L (rad k) b.S Y R) := by
    rw [←ht₀]
    refine he'.weighted (pow_nonneg a'.positive.le 3) (.of_forall fun z => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg a'.positive.le 3)]
  have hx := ht'.add hh (by decide)
  refine (hx.mono ?_).major (.of_forall fun z => ?_)
  · change relayPrice a A c H (board.site hi).S (rad k) Y R ≤ _
    exact le_mul_of_one_le_left hx.choose_spec.1.pos (by norm_num)
  rw [sub_add_cancel]

local notation "rr" => (M*Real.log N*rad j)
variable {board} {x : UnitTorus}

omit [IsProbabilityMeasure μ] in
theorem RelayTrack.begin_far (u : RelayTrack board i j X μ x H c)
    (hi : i ≤ endIndex) (hj : j < endIndex)
    (hH : 0 < H) {κ Y t : ℝ} (h : LiveTest board hi hj.le X H c t Y κ (rr))
    (p : Ends) (hx : (rr)/240 ≤ dist p.1 p.2) :
    let Q := board.shelter i j x
    Capped ((ν₀).restrict Q) 128 (fun z => Reading.report (board.site hi).positive (current board hi hj.le X z) p)
      (quietRate κ (rr) t * Y) := by
  intro Q
  obtain ⟨_,hg⟩ := u.regime
  obtain ⟨L,E,hb,hfee⟩ := h.price
  have hD := h.diameter
  have ht := live_single board hg hi hj.le u.scale hH hb p (by
    linarith only [hD,hx,(stage).pos,board.fit.pos hi,show 0 < A^3*rad i by
      have := (stage).pos; have := board.fit.pos hi; positivity])
  have hs : Q ⊆ (stageRoom).safe (indices i) :=
    fun _ hz => Shot.later_safe (stageRoom) u.before.le hz.1
  refine (ht.mono ?_).mono_measure (Measure.restrict_mono hs le_rfl)
  have := hb.large
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (show (2:ℝ) ≤ 4 by norm_num) (mul_nonneg (Real.exp_pos _).le hH.le)))
    (by positivity)).trans hfee

omit [IsProbabilityMeasure μ] in
theorem RelayTrack.step_far (u : RelayTrack board i j X μ x H c)
    (h₁ : i ≤ l) (h₂ : l ≤ k) (h₃ : k ≤ j) (hj : j < endIndex)
    (p : Ends) (hx : NearPair x p (2*(A^2*rad j))) (a : PulseLensCharges q)
    (hp : Alarm.Thermal.Slender (rtime k))
    (hk : k ≤ endIndex) (hl : l ≤ endIndex)
    (hb : 4*(board.site hl).S ≤ (board.site hk).S)
    {Y : ℝ} (hrow : HeatRows ((ν₀).restrict (board.shelter i j x))
      (current board hl hj.le X) (board.site hl).positive Y)
    (hc : ∀ v : Ends, dist v.1 p.1 + dist v.2 p.2 < (rr)/1000 →
      Capped ((ν₀).restrict (board.shelter i j x)) 128
        (fun z => Reading.report (board.site hl).positive (current board hl hj.le X z) v)
        (quietRate a.κ (rr) (rad k)*Y)) :
    let Q := board.shelter i j x
    Capped ((ν₀).restrict Q) 128 (fun z => Reading.report (board.site hk).positive (current board hk hj.le X z) p)
      (2*relayPrice a A c H (board.site hl).S (rad k) Y (rr)) := by
  intro Q
  obtain ⟨_,hg⟩ := u.regime
  have h₁' := board.level_le hl h₁ hg
  have h₂' := board.level_le hk h₂ hg
  have h₃' := board.level_le hj.le h₃ hg

  have hy : ∀ y ∈ ({p.1,p.2}:Set UnitTorus), dist y x ≤ 2*(A^2*rad j) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro y (rfl|rfl)
    · exact hx.1
    exact hx.2
  refine report_outside board u.jet u.signal hl hk hj.le u.scale u.switches u.exp_beta h₂'
    p (board.shelter_meas _ hj.le _) (fun _ hz => Shot.later_safe (stageRoom) h₃' hz.1)
    ?_ a hp hb hrow hc
  intro z hz y hy'
  refine board.shelter_rest hz h₁' h₃' ?_
  have h₄ : 3*(A^2*rad j) ≤ A^3*rad j := by
    rw [←mul_assoc,pow_succ' A 2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [(stage).large] : 3 ≤ A) (sq_nonneg _)) (board.fit.pos hj.le).le
  linarith only [h₄,hy _ hy',mul_le_mul_of_nonneg_left (board.fit.site_le hg h₃ hj.le) (sq_nonneg A)]


theorem relay_outside (a : PulseLensCharges q) (hM : relayWidth a ≤ M)
    (hM' : 0 < M) (hτ : 0 < τ) (c : ℝ)
    (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] :
    ∀ᶠ N in atTop,
    ∀ {P : ProbabilityMeasure Ω} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ ψ : UnitTorusMollifier} {B : ℝ} {m : Method q.setup}
      {A : ℝ} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {w : Input} (board : Board (F.pinned r₀) w N τ M)
      {k : ℕ} (hj : k+1 < Tangent.Radii.count N A τ),
      pdepth τ 32 < k+1 →
    ∀ {X : Bloc} {H : ℝ} {x : UnitTorus} {μ : Measure ((ℕ→Ω)×(ℕ→Ω))} [IsProbabilityMeasure μ],
      0 < H →
      ∀ i, k+1-(pdepth τ 32+1) ≤ i → i ≤ k →
      A^16*Tangent.Radii.radius N A τ i ≤ Tangent.Radii.radius N A τ k →
      RelayTrack board i (k+1) X μ x H c → RangeBudget board (k:=k+1) X hj H (a.κ/12000) le_rfl →
      PriorHeat board hj.le X H →
      let R := M*Real.log N*Tangent.Radii.radius N A τ (k+1)
      let Q := board.shelter i (k+1) x
      ∀ p : Ends, p.1 = x → R < dist p.1 p.2 → dist p.1 p.2 ≤ A^2*Tangent.Radii.radius N A τ (k+1) →
        Capped ((Seed.product P : Measure (ℕ → Ω)).restrict Q) 128 (fun z => Reading.report (board.site hj.le).positive (current board hj.le hj.le X z) p) (N^(-90:ℝ)*H) := by
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (relay_guard q Ω a c 1)
  obtain ⟨A₁,h₁'⟩ := eventually_atTop.1 (relay_reduce a c)
  have hκ : 0 < a.κ/12000 := by have := a.hκ; positivity
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop A₁,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (200*Real.pi), relay_room a hM',relay_wide a hM,
    Shot.Thermal.gain_power hτ hκ (biasSteps τ*5) (4*(feeRate a.hκ*a.L^2))]
    with N hn₀ hn₁ hn hπ hv hw hg P W φ ψ B m A F r₀ w board k hj hj' X H x μ _ hH i ilo hik hij u ht hu R Q p hp hlow hup
  obtain ⟨C,h⟩ := u.regime
  have hk : k < Tangent.Radii.count N A τ := hj.le
  have hi := hik.trans hk.le
  have hn' := board.fit.low
  have hA := hn.trans hn'
  have ha := (F.pinned r₀).pos
  have hr := board.fit.pos hk.le
  have hr' := board.fit.pos hj.le
  obtain ⟨hsep,hquot,hupper,hgain,hr₁,hr₂,hr₃⟩ := hv hn hn' h hr hr'
    (board.fit.ratio hk).1 (h.bounds board.fit hk).2.2
  have hsize : 2 ≤ M*Real.log N := by
    linarith only [u.width,(TwoLoop.Return.FinitePart.segment φ ψ r₀.val r₀.property).radius_nonneg,m.d.φ.radius_nonneg]
  have hR : Tangent.Radii.radius N A τ (k+1) ≤ R :=
    le_mul_of_one_le_left hr'.le (by linarith only [hsize])
  have hR' := hr'.trans_le hR
  let Y := Real.exp (a.κ/12000*N^(τ/2))*H
  have hY : H ≤ Y := le_mul_of_one_le_left hH.le
    (Real.one_le_exp_iff.mpr (by have := a.hκ;have := board.fit.positive;positivity))
  have hm' := hH.le.trans hY
  have hrow : HeatRows ((Seed.product P : Measure (ℕ → Ω)).restrict
      (board.room.self_of_nhds.safe (level (F.pinned r₀) N τ i))) (current board hi hj.le X)
      (board.site hi).positive Y :=
    ⟨(live_mem board hi hj.le X).1,hm',ht i ilo (hik.trans (Nat.le_succ k))⟩
  have hl := h₀' A (hn₀.trans hn') board u.switches u.dependency hi hj.le u.scale hH hY hrow
    hij (show Tangent.Radii.radius N A τ k ≤ R by linarith only [hR,hsep,hr])
    (by simpa only [one_mul] using hr₁)
  have hsub : Q ⊆ board.room.self_of_nhds.safe (level (F.pinned r₀) N τ (k+1)) := fun _ hz => hz.1
  have hsub' := Measure.restrict_mono
    (show Q ⊆ board.room.self_of_nhds.safe (level (F.pinned r₀) N τ i) from
      fun _ hz => Shot.later_safe _ u.before.le (hsub hz))
    (le_refl (Seed.product P : Measure (ℕ → Ω)))
  have hrow₀ : HeatRows ((Seed.product P : Measure (ℕ → Ω)).restrict Q)
      (current board hi hj.le X) (board.site hi).positive Y :=
    ⟨hrow.measured.mono_measure hsub',hm',fun y => (hrow.prices y).mono_measure hsub'⟩
  have hrow₁ := relay_rows board h hk X hn hH.le hu Q hsub
  have hs₀ := (board.relay_face_price u.switches (hπ.trans hn') hi).1
  obtain ⟨hs₁,hl₁,hu₁⟩ := board.relay_face_price u.switches (hπ.trans hn') hk.le
  obtain ⟨_,hl₂,hu₂⟩ := board.relay_face_price u.switches (hπ.trans hn') hj.le
  have hratio : (Tangent.Radii.radius N A τ k)^2/(board.site hi).S ≤ A^(biasSteps τ) := by
    rw [div_le_iff₀ (board.site hi).positive,board.site_time]
    refine (board.fit.site_ratio h hik hk.le).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hA ?_) (sq_nonneg _))
    unfold biasSteps
    omega
  have hfee := hg ha board.fit.high hgain
  rw [pow_mul] at hfee
  have hfee' := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by have := (board.site hi).positive; positivity) hratio 5)
    (show (0:ℝ) ≤ 4*(feeRate a.hκ*a.L^2) by
      have := feeRate_nn a.hκ
      positivity)).trans hfee
  have hb₁ : 4*(board.site hi).S ≤ (board.site hk.le).S := by
    rw [board.site_time,board.site_time]
    have hx : 2*Tangent.Radii.radius N A τ i ≤ Tangent.Radii.radius N A τ k :=
      (mul_le_mul_of_nonneg_right ((by linarith only [(F.pinned r₀).large] : 2 ≤ A).trans
        (le_self_pow₀ hA (by decide : (16:ℕ) ≠ 0))) (board.fit.pos hi).le).trans hij
    linarith only [pow_le_pow_left₀ (mul_nonneg zero_le_two (board.fit.pos hi).le) hx 2]
  have hm := h₁' A (hn₁.trans hn') hH.le (board.site hi).positive hr
    (by rw [← board.site_time hk.le];linarith only [hb₁,(board.site hi).positive])
    hu₁ hs₀ hm' hr₂ hfee'
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hgain hκ.le)) hH.le)
  have hd : 4*(board.site hk.le).S ≤ (board.site hj.le).S := by
    rw [board.site_time,board.site_time]
    linarith only [pow_le_pow_left₀ (mul_nonneg zero_le_two hr.le) hsep 2]
  obtain ⟨hw₁,hw₂,_⟩ := hw hH.le (board.site hk.le).positive hr'
    (by rwa [board.site_time]) board.fit.high (le_refl (N*H))
  have he := h₁' A (hn₁.trans hn') hH.le (board.site hk.le).positive hr'
    (by rw [← board.site_time hj.le];linarith only [hd,(board.site hk.le).positive])
    hu₂ hs₁ (mul_nonneg (zero_le_one.trans hn) hH.le) hr₃ hw₁ hw₂
  have hReq : R = M*Real.log N*Tangent.Radii.radius N A τ (k+1) := rfl
  let Θ := A^2*Tangent.Radii.radius N A τ (k+1)
  have hq' : NearPair x p Θ :=
    ⟨by rw [hp,dist_self]; exact hR'.le.trans (hlow.le.trans hup),by rw [←hp,dist_comm]; exact hup⟩
  have hu' := hlow.le.trans hup
  have hw₄ : Real.exp (-(a.κ/6000*(R/Tangent.Radii.radius N A τ (k+1)))) ≤ N^(-90:ℝ) := by
    rw [show R/Tangent.Radii.radius N A τ (k+1) = M*Real.log N from
      mul_div_cancel_right₀ _ hr'.ne',Real.rpow_def_of_pos (zero_lt_one.trans_le hn),Real.exp_le_exp]
    have hM₀ := (div_le_iff₀' a.hκ).mp hM
    linarith only [mul_le_mul_of_nonneg_right hM₀ (Real.log_nonneg hn),Real.log_nonneg hn]
  refine Capped.mono (u.step_far hik (Nat.le_succ k) le_rfl hj p ?_ a hl₂ hj.le hk.le hd hrow₁ ?_)
    (he.trans (mul_le_mul_of_nonneg_right hw₄ hH.le))
  · exact ⟨hq'.1.trans (by unfold Θ;linarith only [hR',hu',hReq]),hq'.2.trans (by unfold Θ;linarith only [hR',hu',hReq])⟩
  intro v hv'
  have hp' := hq'.extend hv'
  have hh : NearPair x v (2*Θ) :=
    ⟨hp'.1.trans (by unfold Θ;linarith only [hR',hu',hReq]),hp'.2.trans (by unfold Θ;linarith only [hR',hu',hReq])⟩
  refine Capped.mono (u.step_far le_rfl hik (Nat.le_succ k) hj v hh a hl₁ hk.le hi hb₁ hrow₀ ?_)
    (hm.trans ?_)
  · intro y hy
    refine u.begin_far hi hj hH hl y ?_
    have h₁ := dist_triangle p.1 v.1 p.2
    have h₂ := dist_triangle v.1 v.2 p.2
    have h₃ := dist_triangle v.1 y.1 v.2
    have h₄ := dist_triangle y.1 y.2 v.2
    rw [dist_comm p.1 v.1] at h₁
    rw [dist_comm v.1 y.1] at h₃
    change R/240 ≤ _
    linarith only [h₁,h₂,h₃,h₄,hlow,hR',hv',hy,hReq]
  have hlo : 2*(R/Tangent.Radii.radius N A τ (k+1)) ≤ R/Tangent.Radii.radius N A τ k := by
    rw [←mul_div_assoc,div_le_div_iff₀ hr' hr]
    linarith only [mul_le_mul_of_nonneg_left hsep hR'.le]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (le_mul_of_one_le_left hH.le hn)
    hH.le (Real.exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_left hlo a.hκ.le]


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end