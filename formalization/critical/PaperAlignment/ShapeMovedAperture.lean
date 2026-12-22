import PaperAlignment.ShapeMovedGap
import PaperAlignment.ShapeDriftParallel
import Critical.AnnulusFreeRareFresh

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedApertureOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1200000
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
local instance movedApertureSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedApertureBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open FreeSum LinearFlow TwoLoop.Physical Room Shot
open Trajectory (direction)
open TwoLoop.Return.Difference
local notation "c₁" => 256*(1+|M|)
local notation "ℓ₀" => M*Real.log N
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {l n r o : ℕ} {L : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local notation "Dᵣ" => UnitTorusDomain
local notation "ρ₀" => TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)

open Metric
local instance movedApertureVolume : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩


open Shot.Backheat Shot.Thermal Shot Cubic.Warm Room
private theorem shape_aperture_cost {γ : ℝ} (hg : 0 < γ) (c u : ℝ) :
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

theorem shape_aperture (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B M : ℝ)
    {θ : ℝ} (hθ : 0 < θ) (ht : θ ≤ 1) :
    ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {r : Set.Icc (0:ℝ) 1}
      {w : Input} {J C : ℝ} (d : Board (F.pinned r) w A θ M),
      w ∈ Plate β J A → Regime C A θ → d.DriftReserve →
      ∀ {k : ℕ} (hk : k ≤ Tangent.Radii.count A A θ) (X : Bloc),
        (∀ ρ, A^11*Real.sqrt (F.grid.t (level (F.pinned r) A θ k+1)) ≤ ρ →
          d.driftProximity hk X ρ (Real.exp (-40*A))) ∧
        ∀ p : PT, A^2*Tangent.Radii.radius A A θ k < dist p.1 p.2 →
        ∃ Z : (ℕ → Ω) → ℝ, Bound ν₀ 128 Z (Real.exp (-40*A)) ∧ ∀ᵐ z ∂ν₀,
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
  filter_upwards [hy,hy',proxy_decay hc hγ,shape_aperture_cost hδ c 40,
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


theorem segment_background (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ {A θ M J C : ℝ} {F : ShapeGauges W φ ψ m B A} {r : Shape} {w : Input}
    (d : Board (F.pinned r) w N θ M) {j : ℕ} (hj : j < Tangent.Radii.count N A θ)
    (hp : GreenSum.Room N θ (GreenSum.roomCost β)) (t : UnitTorus),
      Regime C N θ → w ∈ Plate β J A →
      Alarm.Thermal.Slender (Real.log (Tangent.Radii.radius N A θ j)) →
      ((Tangent.Radii.order N A θ j):ℝ) ≤ Real.exp (2*A) →
      letI := d.slice_pos hj
      DistantRows (OffBall.regions W) t
        (fun i z => (d.exactView hj hp).raw t (d.rowBackground hj.le z) i)
        N (N^2) (Real.exp (-14*A)) := by
  obtain ⟨U,hU⟩ := background_charge q
  obtain ⟨D,γ,hD,hγ,hv⟩ := Room.window_compare q
  filter_upwards [eventually_ge_atTop (16384:ℝ),eventually_ge_atTop U,eventually_ge_atTop D,
    eventually_ge_atTop (64/γ),eventually_ge_atTop (Real.exp 2 * (8*(2+1+B+1))),
    eventually_ge_atTop (2*max φ.radius ψ.radius),eventually_ge_atTop m.d.φ.radius,
    eventually_ge_atTop m.dependency] with N hn hnU hnD hγN ht hφ hm ha₀
  intro A θ M J C F rₛ w d j hj hp t hr hw hs ho
  let s := F.pinned rₛ
  letI := d.slice_pos hj
  let r := Tangent.Radii.radius N A θ j
  let Q := 2*A^11*r
  let V i := fun z => (d.exactView hj hp).raw t (d.rowBackground hj.le z) i
  have ha := d.fit.low
  have ha' := d.fit.high
  have hn' : 0 < N := by linarith
  have hA : 240 ≤ A := by linarith
  have h₁ : 1 ≤ A := by linarith
  have hb : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2 :=
    (ht.trans ha).trans (le_self_pow₀ h₁ (by decide))
  have hd : D ≤ Real.exp A := by linarith only [hnD,ha,Real.add_one_le_exp A]
  have hg : 64 ≤ γ*A^10 := by
    rw [mul_comm]
    exact (div_le_iff₀ hγ).mp ((hγN.trans ha).trans (le_self_pow₀ h₁ (by decide)))
  have hni : U ≤ N^2 := hnU.trans (le_self_pow₀ (by linarith) (by decide))
  have hv₁ (i) : Measurable (V i) := d.field_stripe_meas hj _ _ _
  have hv₂ (i) : Bound (ν₀) 2 (V i) (N^2) := by
    refine Capped.bound ?_ (hv₁ i).aestronglyMeasurable
    have hc : Bound (ν₀) 2 (fun _ => N^2) (N^2) :=
      Bound.constant (by rw [Real.norm_of_nonneg (sq_nonneg N)])
    refine hc.capped.major (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg N),Real.norm_eq_abs]
    exact (hU d hj hs hp t i z).trans hni
  refine ⟨hv₂,?_⟩
  intro h i j' hj'
  have hr' := d.fit.pos hj.le
  have hq : Q < dist (tile t i) (tile t j')/3 := by
    unfold FreeSum.separation at hj'
    rw [one_div, inv_order hj] at hj'
    have h₁ := (lt_div_iff₀ hr').mp hj'
    have h₂ := pow_le_pow_left₀ s.pos.le ha' 11
    rw [mul_pow] at h₂
    have h₃ := mul_le_mul_of_nonneg_right hn (show 0 ≤ N^11 by positivity)
    have h₄ : 6*A^11 ≤ N^12 := by
      rw [show (12:ℕ) = 11 + 1 by decide,pow_add,pow_one]
      linarith only [h₂,h₃,pow_nonneg hn'.le 11]
    unfold Q r
    linarith only [h₁,mul_le_mul_of_nonneg_right h₄ hr'.le]

  let μ := twins W (testing Q (tile t i))
  have hk : Bound μ 2 (fun z => V i z.1 - V i z.2) (Real.exp (-16*A)) := by
    have hk : Bound μ 2 (fun _ => Real.exp (-16*A)) (Real.exp (-16*A)) :=
      Bound.constant (by rw [Real.norm_of_nonneg (Real.exp_pos _).le])
    have hm' : Measurable (fun z : (ℕ → Ω) × (ℕ → Ω) => V i z.1 - V i z.2) :=
      ((hv₁ i).comp measurable_fst).sub ((hv₁ i).comp measurable_snd)
    refine Capped.bound (hk.capped.major ?_) hm'.aestronglyMeasurable
    filter_upwards [d.stripe_agreement hj t i hr hw hb (show 2*(TwoLoop.Return.FinitePart.segment φ ψ rₛ.val rₛ.property).radius ≤ A from hφ.trans ha) (hm.trans ha) (ha₀.trans ha)]
      with z hz
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply d.stripe_variation hj hp t i hA ho hD.le hd hg
    intro p hu
    let σ := s.scheduled d.fit d.small hj.le
    have hx := hv (d.room.self_of_nhds) σ.bound σ.arc hs
      (x:=tile t i) (R:=Q) (by unfold Q r; positivity) hz p hu
    dsimp only at hx
    rw [Real.exp_log hr'] at hx
    exact hx
  have hu := (OffBall.regions W).mono (closedBall_subset_ball (x:=tile t i) hq)
  refine (Twin.wider_pair hu (h _) ((hv₂ i).integral (by decide)) hk).mono ?_
  rw [←two_mul,show -14*A = (2*A)+(-16*A) by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith only [h₁,Real.add_one_le_exp (2*A)]) (Real.exp_pos _).le




end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end
