import PaperAlignment.ShapeMovedWindow
import Critical.AnnulusFreeRareBuckle

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedBeltOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedBeltSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedBeltBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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
local instance movedBeltVolume : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

private theorem integral_piece {α : Type} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {b c : ℝ} (hb : 0 ≤ b) {V : Set (PT)} (hV : MeasurableSet V)
    (F : PT → α → ℝ) (hF : Measurable (Function.uncurry F))
    (hu : ∀ v ∈ V, Bound ν 2 (F v) b) (hv : (π₀).real V ≤ c) :
    Bound ν 2 (fun z => ∫ v in V, F v z ∂π₀) (c*b) := by
  have h := second_scaled (ν:=π₀) (Y:=F) (B:=(π₀).real V*b) hV hF
    (mul_nonneg measureReal_nonneg hb)
    (fun v hv => by simpa only [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg,smul_eq_mul] using
      (hu v hv).scale ((π₀).real V))
  exact h.mono (mul_le_mul_of_nonneg_right hv hb)

private theorem belt_integral {α : Type} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {b c r ℓ : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 < r)
    (x : UnitTorus) (F : PT → α → ℝ) (hF : Measurable (Function.uncurry F))
    (hi : ∀ z, Integrable (fun p => F p z) (π₀))
    (hu : ∀ p : PT, ℓ*r < dist p.1 p.2 → dist p.1 p.2 ≤ A^2*r → Bound ν 2 (F p) b)
    (hv : ∀ p : PT, A^2*r < dist p.1 p.2 → Bound ν 2 (F p) c) :
    Bound ν 2 (fun z => ∫ v in middleBand r ℓ x, F v z ∂π₀)
      (r^8*(2*(|A^2|+1))^4*b + c) := by
  let U := middleBand r ℓ x
  let V := U ∩ FreeSum.patch r (A^2) x
  have hU := middleBand_meas r ℓ x
  have hV : MeasurableSet V := hU.inter (FreeSum.patch_meas _ _ _)
  have he : ∀ z, (∫ p in U, F p z ∂π₀) =
      (∫ p in V, F p z ∂π₀) + (∫ p in U \ V, F p z ∂π₀) := by
    intro z
    rw [integral_diff hV (hi z).integrableOn inter_subset_left]
    ring
  have h₁ := integral_piece hb hV F hF (fun p hp => hu p
    (lt_of_not_ge (fun h => hp.1.2 ⟨hp.1.1.1,h⟩)) hp.2.2)
    ((measureReal_mono (show V ⊆ Shot.cube r (A^2) x from inter_subset_right)).trans
      (Shot.cube_volume hr (A^2) x))
  have h₂ := integral_piece hc (hU.diff hV) F hF (fun p hp => hv p
    (lt_of_not_ge (fun h => hp.2 ⟨hp.1,hp.1.1.1,h⟩)))
    ((measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one)
  change Bound ν 2 (fun z => ∫ v in U, F v z ∂π₀) _
  simp_rw [he]
  rw [one_mul] at h₂
  exact h₁.add h₂ (by decide)

def MiddleReports (hj : j < endIndex) (X : Bloc) (H : ℝ) : Prop :=
  ∀ p : PT, (ℓ₀)*rad j < dist p.1 p.2 → dist p.1 p.2 ≤ A^2*rad j →
    Capped ((ν₀).restrict ((stageRoom).safe (level (stage) N τ j))) 2
      (fun z => Reading.report (board.site hj.le).positive (Move.current board hj.le hj.le X z) p) (N^(-80:ℝ)*H)

theorem west_pair (hj : j < endIndex) (ha : 64 ≤ A) (hh : 0 ≤ H)
    (hd : WindowDistant board hj X)
    (hc : (Shot.factor A (rₓ) w.2.1.2.1 X) ≤ Real.exp (8*A)*H)
    (p : PT) (hp : A^2*rad j < dist p.1 p.2) :
    Capped ((ν₀).restrict ((stageRoom).safe (level (stage) N τ j))) 2
      (fun z => Reading.report (board.site hj.le).positive (Move.current board hj.le hj.le X z) p) (Real.exp (-31*A)*H) := by
  have hf₀ := Shot.factor_pos A (rₓ) w.2.1.2.1 X
  have hu : (Shot.factor A (rₓ) w.2.1.2.1 X)*Real.exp (-40*A) ≤ Real.exp (-31*A)*H := by
    refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans ?_
    rw [mul_right_comm _ H,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hh
  obtain ⟨Z,hZ,hz⟩ := hd p hp
  have hm := (stageRoom).safe_meas ((stage).scheduled board.fit board.small hj.le).bound
  refine ((((hZ.limit (by decide : 2 ≤ 128)).mono_measure Measure.restrict_le_self).capped.weighted hf₀.le ?_).mono hu)
  filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae hz] with z h h'
  exact h' h

theorem belt_read (hj : j < endIndex) (hp : GreenSum.Room N τ (GreenSum.roomCost β))
    (t : UnitTorus) (i : C₁) (ha : 64 ≤ A) (hh : 0 ≤ H)
    (hd : WindowDistant board hj X)
    (hc : (Shot.factor A (rₓ) w.2.1.2.1 X) ≤ Real.exp (8*A)*H)
    (hm : MiddleReports board hj X H) :
    let S := (stageRoom).safe (level (stage) N τ j)
    let L := board.beltForm hj hp t i
    Capped ((ν₀).restrict S) 2 (fun z => L (Move.rowDirection board hj.le X z) + L (seedEntry board hj.le X))
      ((rad j)^8*(2*(|A^2|+1))^4*(N^(-80:ℝ)*H) + Real.exp (-31*A)*H) := by
  intro S L
  let ν := (ν₀).restrict S
  let σ := (stage).scheduled board.fit board.small hj.le
  let Z := Move.current board hj.le hj.le X
  have hZ : AEStronglyMeasurable Z ν := (live_mem board hj.le hj.le X).aestronglyMeasurable
  let T := hZ.mk Z
  let F (v : PT) z := (σ.cubeEntry (stageRoom) (T z) v).re
  have hme (v : PT) : Measurable (F v) := by
    have hc : Continuous (fun V => (σ.cubeEntry (stageRoom) V v).re) := by
      unfold Shot.cubeEntry physicalHeatSmoothedKernel; fun_prop
    exact (hc.comp_stronglyMeasurable hZ.stronglyMeasurable_mk).measurable
  have hF : Measurable (Function.uncurry F) := by
    refine measurable_uncurry_of_continuous_of_measurable ?_ ?_
    · intro z
      exact Complex.continuous_re.comp (continuous_const.mul
        (continuous_physicalHeatSmoothedKernel (Shot.warm_pos (board.site hj.le).positive) (T z)))
    · exact hme

  have hi (z) : Integrable (fun p => F p z) (π₀) :=
    (Complex.continuous_re.comp (continuous_const.mul
      (continuous_physicalHeatSmoothedKernel (Shot.warm_pos (board.site hj.le).positive) (T z)))).integrable_of_hasCompactSupport
      (μ:=π₀) (HasCompactSupport.of_compactSpace _)
  have he (v : PT) {b : ℝ} (hv : Capped ν 2 (fun z =>
      Reading.report (board.site hj.le).positive (Z z) v) b) : Bound ν 2 (F v) b := by
    refine Capped.bound (hv.major ?_) (hme v).aestronglyMeasurable
    filter_upwards [hZ.ae_eq_mk] with z hz
    change ‖(Reading.report (board.site hj.le).positive (hZ.mk Z z) v).re‖ ≤ _
    rw [←hz,Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  have hn := zero_lt_one.trans board.fit.positive
  have hs := belt_integral (A:=A) (ℓ:=ℓ₀) (show 0 ≤ N^(-80:ℝ)*H by positivity)
    (show 0 ≤ Real.exp (-31*A)*H by positivity) (board.fit.pos hj.le) (tile t i)
    F hF hi (fun p h₁ h₂ => he p (hm p h₁ h₂))
    (fun p h₁ => he p (west_pair board hj ha hh hd hc p h₁))
  refine hs.capped.major ?_
  have hS : MeasurableSet S := (stageRoom).safe_meas σ.bound
  filter_upwards [hZ.ae_eq_mk,ae_restrict_mem hS] with z hz ht
  rw [row_direction_at board hj.le X z ht,map_sub,sub_add_cancel]
  change ‖L (Z z)‖ ≤ ‖∫ p in middleBand (rad j) (ℓ₀) (tile t i), F p z ∂π₀‖
  rw [hz,board.belt_apply]
  exact le_rfl

private theorem centered_fee {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {S : Set α} {Y : α → ℝ} {a D T u b : ℝ}
    (hi : Integrable Y μ) (hc : (∫ z, Y z ∂μ) = 0)
    (hy : Bound μ 256 (fun z => Y z + a) D)
    (hs : MeasurableSet S) (hp : μ.real Sᶜ ≤ Real.exp (-256*T))
    (hcost : D*Real.exp (-127*T) ≤ u)
    (h : Capped (μ.restrict S) 2 (fun z => Y z + a) b) :
    Bound μ 2 Y (b+u+(b+u)) := by
  let Z := fun z => Y z + a
  have hn : Bound μ 2 (Sᶜ.indicator Z) (D * Real.exp (-127*T)) := by
    refine ((hy.shorten (by decide : 2 ≤ 256) (by decide) _).indicator hs.compl).mono ?_
    refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow
      measureReal_nonneg hp (by norm_num : (0:ℝ) ≤ 1/(2:ℕ)-1/(256:ℕ))).trans_eq ?_) hy.pos
    rw [←Real.exp_mul]
    norm_num
    ring_nf
  have hl := (h.bound (hy.measured.mono_measure Measure.restrict_le_self)).indicator hs
  have hu : Bound μ 2 Z (b+u) := by
    have hh := hl.add (hn.mono hcost) (by decide)
    have he : (fun z => (S.indicator Z) z + (Sᶜ.indicator Z) z) = Z := by
      funext z
      by_cases hz : z ∈ S <;> simp [hz]
    simpa only [he,Z] using hh
  have hm := hu.mean (by decide)
  dsimp only [Z] at hm
  rw [integral_add hi (integrable_const a),hc,zero_add,integral_const,
    measureReal_univ_eq_one,one_smul] at hm
  simpa only [Z,add_sub_cancel_right] using hu.sub (.constant hm) (by decide)

private theorem belt_cost {n : ℕ} (hn : 64 ≤ N) (ha : N ≤ A) (ha' : A ≤ 2*N)
    (hp : 4*N^260 ≤ Real.exp N) (hh : 0 ≤ H) (ho : (n:ℝ) ≤ Real.exp (2*A))
    {r : ℝ} (hr : r = (n:ℝ)⁻¹) (hr' : 0 < r) :
    let b := r^8*(2*(|A^2|+1))^4*(N^(-80:ℝ)*H)+Real.exp (-31*A)*H
    let u := Real.exp (-31*A)*H
    ‖-((n:ℝ)^8)‖ * (b+u+(b+u)) ≤ N^(-61:ℝ)*H := by
  intro b u
  have hN : 0 < N := by linarith
  have hN' : 1 ≤ N := by linarith
  have hA : 0 < A := by linarith
  have hn' : 0 < (n:ℝ) := by rw [hr] at hr'; exact inv_pos.mp hr'
  have hu : (n:ℝ)^8*u ≤ N^(-62:ℝ)*H := by
    unfold u
    rw [←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hh
    calc
      _ ≤ Real.exp (2*A)^8*Real.exp (-31*A) := by gcongr
      _ ≤ Real.exp (-N) := by
        rw [←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]
        push_cast
        linarith
      _ ≤ _ := by
        rw [Real.exp_neg,Real.rpow_neg hN.le,show (62:ℝ)=(↑(62:ℕ):ℝ) by norm_num,Real.rpow_natCast]
        exact inv_anti₀ (by positivity)
          ((pow_le_pow_right₀ hN' (by decide : 62 ≤ 260)).trans
            (by linarith only [hp,pow_nonneg hN.le 260]))
  have hq : (2*(|A^2|+1))^4*(N^(-80:ℝ)*H) ≤ N^(-62:ℝ)*H := by
    have hl : 2*(|A^2|+1) ≤ N^3 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      linarith only [one_le_pow₀ (n:=2) hN',pow_le_pow_left₀ hA.le ha' 2,
        mul_le_mul_of_nonneg_right hn (sq_nonneg N)]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl 4)
      (by positivity : 0 ≤ N^(-80:ℝ)*H)).trans ?_
    rw [←pow_mul,←mul_assoc,←Real.rpow_natCast,←Real.rpow_add hN]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN' (by norm_num)) hh
  have he : (n:ℝ)^8*b ≤ N^(-62:ℝ)*H + N^(-62:ℝ)*H := by
    unfold b
    rw [mul_add,←mul_assoc ((n:ℝ)^8),←mul_assoc ((n:ℝ)^8),←mul_pow,hr,mul_inv_cancel₀ hn'.ne',one_pow,one_mul]
    exact add_le_add hq hu
  rw [norm_neg,Real.norm_of_nonneg (by positivity)]
  have he' : N*N^(-62:ℝ) = N^(-61:ℝ) := by
    rw [show (-61:ℝ) = 1+(-62:ℝ) by norm_num,Real.rpow_add hN,Real.rpow_one]
  rw [←he']
  linarith only [he,hu,mul_le_mul_of_nonneg_right
    (by linarith only [hn] : (6:ℝ) ≤ N) (by positivity : 0 ≤ N^(-62:ℝ)*H)]

theorem belt_small (hj : j < endIndex) (hp : GreenSum.Room N τ (GreenSum.roomCost β))
    (t : UnitTorus) (i : C₁)
    (hb : board.RowBudget) (hm : Payment board)
    (hh : Full board X 256 H (historyExponent m+52))
    (hf : ‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 64 ≤ N) (hc : cellPrice N M ≤ N)
    (hord : (ord:ℝ) ≤ Real.exp (2*A)) (hlarge : 4*N^260 ≤ Real.exp N)
    (hμ : (ν₀).real board.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hd : WindowDistant board hj X)
    (hσ : Shot.factor A (rₓ) w.2.1.2.1 X ≤ Real.exp (8*A)*H)
    (hmid : MiddleReports board hj X H) :
    Bound ν₀ 2 (fun z => centeredMeasurement board hj X t i z -
      (board.exactView hj hp).raw t (Move.rowDirection board hj.le X z) i) (N^(-61:ℝ)*H) := by
  let L := board.beltForm hj hp t i
  have hh' := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hA := hn.trans board.fit.low
  have hi := row_direction_zero board hj.le X hb L
  obtain ⟨D,hY,hD⟩ := point_price board hj L (board.belt_size hj hp t i) hb hm hh hf hn hc
  have he := belt_read board hj hp t i hA hh' hd hσ hmid
  have hw' := (measureReal_mono (Set.compl_subset_compl.mpr (board.safe j hj))).trans hμ
  have hz := (stageRoom).safe_meas ((stage).scheduled board.fit board.small hj.le).bound
  have ht := centered_fee hi.1 hi.2 hY hz hw'
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hY.pos)
      (Real.exp_pos _).le).trans (outer_charge hA (by linarith only [hn]) hh' hD)) he
  have hx := (ht.scale (-((ord:ℝ)^8))).mono
    (belt_cost hn board.fit.low board.fit.high hlarge hh' hord (inv_order hj).symm (board.fit.pos hj.le))
  have hk (z) : -((ord:ℝ)^8)*L (Move.rowDirection board hj.le X z) =
      centeredMeasurement board hj X t i z - (board.exactView hj hp).raw t (Move.rowDirection board hj.le X z) i := by
    unfold L
    rw [beltForm,ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.sub_apply,
      View.rawForm_apply,neg_mul,←mul_assoc, ←mul_pow]
    have h₀' : (0:ℝ) < ord := by
      letI := board.slice_pos hj
      exact_mod_cast NeZero.pos (ord)
    rw [←inv_order hj,mul_inv_cancel₀ h₀'.ne',one_pow,one_mul,neg_sub]
    rfl
  simpa only [hk,smul_eq_mul] using hx


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end