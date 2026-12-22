import Critical.AnnulusFreeRareApart
import PaperAlignment.ShapeMovedSide
import PaperAlignment.ShapeMovedPass
import PaperAlignment.ShapeSolveSpatial

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedAcrossOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedAcrossSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedAcrossBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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
variable {board}
theorem relay_dawn (a : PulseInitial q) {o : ℕ}
    (ho : 1 ≤ o) (hH : 0 < H)
    (hj : j < endIndex)
    (hh : relayWindow board X hj.le H (A^o)) (hc : a.C ≤ A)
    (hs : Alarm.Thermal.Slender (rtime j))
    (hd' : board.DecisionSignals) (h : Regime C N τ)
    (p : Ends) (hx : M*Real.log N*rad j < dist p.1 p.2)
    (hR : a.C ≤ M*Real.log N)
    (hM : 20000000 ≤ M*Real.log N) (hU : M*Real.log N*rad j ≤ 1) :
    let S := (board.site hj.le).S
    let P₀ := 12*(A^o)^2
    let D := A^o * H/S
    let E := Real.exp (-(a.γ*(M*Real.log N)))
    Capped ((ν₀).restrict ((stageRoom).safe (indices j))) 128
      (fun z => Reading.report (board.site hj.le).positive (current board hj.le hj.le X z) p)
      ((S^3*earlyCost P₀ E S)*(2*D)) := by
  intro S P₀ D E
  let S₁ := (stageRoom).safe (indices j)
  let R := M*Real.log N*rad j
  have hr' := board.fit.pos hj.le
  have h₁ : 2 ≤ M*Real.log N := by linarith only [hM]
  have h₂ : 0 < R := mul_pos (zero_lt_two.trans_le h₁) hr'
  have hS : 0 < S := (board.site hj.le).positive
  have hv : H + ‖kinetic (forward (rₓ) w.2.1.2.1 X).2.1‖ ≤ (board.site hj.le).S*D := by
    refine le_trans hh.2.1 ?_
    change A^o * H ≤ S*(A^o * H/S)
    rw [mul_div_cancel₀ _ hS.ne']
  have hP : 1 ≤ A^o := one_le_pow₀ (by linarith only [(stage).large])
  have hP' : 1 ≤ P₀ := by unfold P₀; linarith only [one_le_pow₀ (n:=2) hP]
  have hm' : M*Real.log N = R/Real.exp (rtime j) := by
    rw [Real.exp_log hr']
    exact (mul_div_cancel_right₀ _ hr'.ne').symm
  let v := (stage).scheduled board.fit board.small hj.le
  obtain ⟨hl,_⟩ := a.leg (stageRoom) v.bound v.arc hs h₂ hP
    (hc.trans (le_self_pow₀ (by linarith only [(stage).large]) (Nat.ne_of_gt ho)))
    (hR.trans_eq hm') hh.1
  have he : initialError a.γ R (rtime j) = E := by unfold initialError;rw [←hm']
  have he₀ : 0 ≤ E := (Real.exp_pos _).le
  have he₁ : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg a.pos.le (zero_le_two.trans h₁)))
  have hleg (z : Z₀) (y : UnitTorus) :
      EarlyLeg (board.site hj.le) z (normalPulse (board.site hj.le) y) y (initialRadius R) P₀ E := by
    rw [←he]
    exact hl z y
  have hc' : Capped ((ν₀).restrict S₁) 128 (totalMotion board hj.le X (indices j)) D := by
    have hc₀ := hh.2.2.short Set.univ (K:=0) (by
      rw [mul_zero,Real.exp_zero,Measure.real_def,Measure.restrict_apply_univ]
      exact measureReal_le_one)
    rw [Measure.restrict_univ,neg_zero,Real.exp_zero,mul_one] at hc₀
    exact hc₀
  obtain ⟨hl₁,_,hend⟩ := board.scheduled_radius h hj.le
  have hr₀ : 0 < initialRadius R := by unfold initialRadius; positivity
  have hr₁ : 9*(256*initialRadius R) ≤ 1 := by unfold initialRadius R;linarith only [hU]
  have hw : rad j ≤ initialRadius R := by
    unfold initialRadius R
    linarith only [mul_le_mul_of_nonneg_right hM hr'.le]
  have hs₀ : (board.site hj.le).S ≤ (initialRadius R)^2 := by
    rw [board.site_time]
    exact pow_le_pow_left₀ hr'.le hw 2
  refine early_single hc' (mul_nonneg (pow_nonneg hS.le _) (earlyCost_nn _ _ _)) ?_
  filter_upwards [ae_restrict_mem ((stageRoom).safe_meas v.bound),
    ae_restrict_of_ae (totalMotion_reach board hj.le X hl₁)] with z hz ht'
  rw [relay_normal board hj.le X z p,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (pow_nonneg (board.site hj.le).positive.le _),norm_neg,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((early_far _ _ hH hr₀ hr₁ hs₀ hP' he₀ he₁
    (hleg z _) (hleg z _) ?_ ?_).trans (early_fee hS hP' he₀ he₁ hv (norm_nonneg _)))
    (pow_nonneg hS.le _)
  · unfold initialRadius
    change R < dist _ _ at hx
    linarith only [h₂,hx]
  intro u u' hu hu'
  rw [←inner_conj_symm]
  have hm : ⟪totalMotion board hj.le X (indices j) z (u':H₀),(u:H₀)⟫_ℂ = 0 := by
    apply ht' hz hu' hu
    rw [dist_comm]
    unfold initialRadius
    change R < dist _ _ at hx
    linarith only [hend,hw,show 20000000*rad j ≤ R from
      mul_le_mul_of_nonneg_right hM hr'.le,hx,h₂]
  rw [hm,map_zero]

variable (board)
def OffAxis (hj : j < endIndex) (X : Bloc) (H : ℝ) : Prop :=
  ∀ p : Ends, M*Real.log N*rad j < dist p.1 p.2 → dist p.1 p.2 ≤ A^2*rad j →
    let S := (stageRoom).safe (indices j)
    let F := fun z => Reading.report (board.site hj.le).positive (current board hj.le hj.le X z) p
    Capped ((ν₀).restrict S) 128 F (2*(N^(-15:ℝ)*H)) ∧ Capped ((ν₀).restrict S) 2 F (N^(-80:ℝ)*H)

theorem off_axis (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup)
    (a : PulseLensCharges q) (b : PulseInitial q)
    (hM : relayWidth a ≤ M) (hM' : 0 < M) (hτ : 0 < τ) (c : ℝ)
    (o : ℕ) (ho : 1 ≤ o) (hsize : relayThreshold b.γ o ≤ M) :
    ∀ᶠ N in atTop, ∀ {A C J : ℝ} {w : Input} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} (board : Board (F.pinned r₀) w N τ M),
      DecisionJets W (TwoLoop.Return.FinitePart.segment φ ψ r₀.val r₀.property) m B → board.DecisionSignals → w ∈ Plate β J A →
      Regime C N τ → ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A τ),
      ∀ {X : Bloc} {H : ℝ}, 0 < H → Full board X 128 H c →
      board.room.self_of_nhds.Activation (level (F.pinned r₀) N τ j)
        (Real.exp (-A/50)) →
      (j ≤ pdepth τ 32 → relayWindow board X hj.le H (A^o)) →
      RangeBudget board (k:=j) X hj H (a.κ/12000) le_rfl → (∀ {k : ℕ}, ∀ hk : k+1=j, ∀ h : k < Tangent.Radii.count N A τ, PriorHeat board h X H) →
      RemoteAlarm board hj X H → OffAxis board hj X H := by
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (shape_switch_ready W φ ψ m B)
  obtain ⟨A₁,h₁'⟩ := eventually_atTop.1 (relay_outage q B τ Ω)
  filter_upwards [relay_outside a hM hM' hτ c Ω,
    relay_decay (by norm_num : (0:ℝ) < 1/100) 1 zero_le_one,
    relay_decay (by norm_num : (0:ℝ) < 63/(128*80)) 0 zero_le_two,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (20000000/M)),relay_discount b.pos o hsize,
    eventually_ge_atTop A₀,eventually_ge_atTop A₁,eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (200*Real.pi),eventually_ge_atTop (1/β),eventually_ge_atTop b.C,
    eventually_ge_atTop (2*(max φ.radius ψ.radius)),eventually_ge_atTop m.d.φ.radius,
    eventually_ge_atTop m.dependency,eventually_ge_atTop (Real.exp 2 * (8*(2+1+B+1))),
    eventually_ge_atTop (15*M),Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop ((2+2*(max φ.radius ψ.radius)+2*m.d.φ.radius)/M)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (b.C/M))]
    with N late damp speed far discount hn₀ hn₁ hN hπ hβ hC hφ hm ha hB hm' hwidth hL A C J w F r₀ board
      hd hs hw h j hj X H hH hscale hact hwin htest hprev hact' p hp hup S U
  have hn := one_le_two.trans hN
  have hn' := board.fit.low
  have hA := hn.trans hn'
  have hr := h₀' A (hn₀.trans hn') F r₀
  have hbad := h₁' A (hn₁.trans hn') board h hj hact p.1
  have hu := (div_le_iff₀' hM').mp hwidth
  have hu' := (div_le_iff₀' hM').mp hL
  have hgap : 15*(M*Real.log N) ≤ A^3 := by
    rw [←mul_assoc]
    have hx : Real.log N ≤ A := by linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hn),hn']
    exact (mul_le_mul (hm'.trans hn') hx (Real.log_nonneg hn) (F.pinned r₀).pos.le).trans
      ((sq A).symm.trans_le (pow_le_pow_right₀ hA (by decide)))
  have hb' := (hB.trans hn').trans (le_self_pow₀ hA (by decide : (2:ℕ) ≠ 0))
  by_cases hj' : j ≤ pdepth τ 32
  · have hm₀ := (board.relay_face_price hr (hπ.trans hn') hj.le).2.1
    have hr : A^2*Tangent.Radii.radius N A τ j ≤ 1 := by
      have hh := (damp hn' board.fit.high zero_le_one le_rfl).2
      have he := Real.exp_le_exp.mpr (board.radius_upper hj.le)
      rw [Real.exp_log (board.fit.pos hj.le),show -A/100 = -(1/100*A) by ring] at he
      simp only [one_mul,mul_one] at hh
      exact (mul_le_mul (pow_le_pow_right₀ hA (by decide : 2 ≤ 5*1)) he
        (board.fit.pos hj.le).le (by positivity)).trans (hh.trans
          (Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)))
    have hh := relay_dawn b ho hH hj (hwin hj') (hC.trans hn') hm₀ hs h p hp hu'
      ((div_le_iff₀' hM').mp far) (hp.le.trans (hup.trans hr))
    have fc := (discount hn' board.fit.high hH.le (board.site hj.le).positive).1
    have hc := hh.mono (show _ ≤ N^(-80:ℝ)*H by
      exact (le_mul_of_one_le_left hh.pos one_le_two).trans fc)
    refine ⟨hc.mono ?_,?_⟩
    · exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn
        (by norm_num : (-80:ℝ) ≤ -15)) hH.le).trans (le_mul_of_one_le_left
          (by have := zero_lt_one.trans_le hn;positivity) one_le_two)
    have hS := board.room.self_of_nhds.safe_meas ((F.pinned r₀).scheduled board.fit board.small hj.le).bound
    obtain ⟨Z,hZ,hz⟩ := hc
    refine ⟨S.indicator Z,((hZ.indicator hS).limit (by decide)).mono_measure
      Measure.restrict_le_self,?_⟩
    filter_upwards [hz,ae_restrict_mem hS] with z hz' hz''
    rwa [Set.indicator_of_mem hz'']
  have hl := lt_of_not_ge hj'
  cases j with
  | zero => omega
  | succ k =>
    obtain ⟨i,hik,hilo,hix,hxi,hbefore,hroom⟩ := board.latest_relay h hj hl
    have hflags := hprev rfl hj.le
    letI := board.slice_pos hj
    let u : Local.Lattice.Site (Tangent.Radii.order N A τ (k+1)) := 0
    let t := p.1 - Local.Lattice.center u
    have he := board.saved_prefix hj t u
    rw [show t + Local.Lattice.center u = p.1 by unfold t; rw [sub_add_cancel]] at he
    have htrack : RelayTrack board i (k+1) X (board.savedLaw hj t u) p.1 H c := by
      refine ⟨hd,hs,⟨C,h⟩,⟨J,hw⟩,hscale,hr,?_,hu,hgap,hb',hφ.trans hn',
        hm.trans hn',ha.trans hn',he,hbefore,hroom.trans ?_⟩
      · exact (hβ.trans hn').trans (by linarith only [Real.add_one_le_exp A])
      exact mul_le_mul_of_nonneg_right
        (by linarith only [hu,show 0 ≤ max φ.radius ψ.radius from φ.radius_nonneg.trans (le_max_left _ _),m.d.φ.radius_nonneg]) (board.fit.pos hj.le).le
    have hd₀ := late board hj hl hH i hilo hik.le hix htrack htest hflags p rfl hp hup
    have hsub : board.relayCalm (k+1) p.1 ⊆ board.shelter i (k+1) p.1 := by
      unfold relayCalm nearFace
      rw [if_neg hj']
      intro z hz
      have hh := (hik.le.trans (Nat.le_succ k)).trans hj.le
      exact ⟨hz.1,board.shelter_rest (i:=k+1-(pdepth τ 32+1)) (j:=k+1) (k:=k+1)
        hz (board.level_le hh hilo h) le_rfl (by rw [dist_self,add_zero])⟩
    have hbad' := (mul_le_mul_of_nonneg_left (measureReal_mono
      (show S \ board.shelter i (k+1) p.1 ⊆ S \ board.relayCalm (k+1) p.1 from
        fun z hz => ⟨hz.1,fun hs => hz.2 (hsub hs)⟩))
      zero_le_two).trans hbad
    have hfast := (speed hn' board.fit.high hH.le le_rfl).2
    simp only [mul_zero,pow_zero,mul_one] at hfast
    exact Gauge.Board.active_price (board.room.self_of_nhds.safe_meas ((F.pinned r₀).scheduled board.fit board.small hj.le).bound)
      (board.shelter_meas i hj.le p.1) hN hH.le hbad' hfast
      hd₀ (hact' hl i hik hilo hxi p hp hup)


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end
